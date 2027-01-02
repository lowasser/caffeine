/*
 * Copyright 2026 Ben Manes. All Rights Reserved.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package com.github.benmanes.caffeine.cache;

import static com.github.benmanes.caffeine.cache.BoundedLocalCache.ADMIT_HASHDOS_THRESHOLD;
import static com.github.benmanes.caffeine.cache.ClimberInvariants.assertMiniature;
import static com.github.benmanes.caffeine.cache.WindowClimber.MiniatureClimber.SAMPLE_MIX;
import static com.google.common.truth.Truth.assertThat;
import static com.google.common.truth.Truth.assertWithMessage;
import static org.junit.jupiter.params.provider.Arguments.arguments;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Random;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import com.google.errorprone.annotations.Var;

/**
 * Tests that a miniature replays the cache's eviction policy exactly: request by request it agrees
 * with a model built from linked sets, admitting by the same sketch and random draws, and its
 * regions end in the model's order. The sketch is small enough to reset during each run.
 *
 * @author ben.manes@gmail.com (Ben Manes)
 */
final class MiniatureTest {

  @ParameterizedTest
  @MethodSource("geometries")
  void record_agreesWithTheModel(int maximum, int windowMaximum, int protectedMaximum) {
    for (boolean clustered : new boolean[] {false, true}) {
      var miniature = new Miniature(maximum, windowMaximum, protectedMaximum);
      var model = new Model(maximum, windowMaximum, protectedMaximum);
      var workload = new Workload(maximum, clustered);
      var sketch = new FrequencySketch();
      sketch.ensureCapacity(maximum);

      @Var int hits = 0;
      int requests = 100 * Math.max(maximum, FrequencySketch.MIN_SKETCH_SIZE);
      for (int i = 0; i < requests; i++) {
        int mixed = workload.next();
        int hash = mixed * Miniature.INVERSE_MIX;
        int draw = workload.random.nextInt();
        sketch.incrementByHash(hash);
        boolean hit = model.record(hash, sketch, draw);
        assertWithMessage("request %s, clustered=%s", i, clustered)
            .that(miniature.record(mixed, sketch, draw)).isEqualTo(hit);
        hits += hit ? 1 : 0;
      }
      assertMiniature(miniature);
      assertThat(order(miniature, Miniature.WINDOW)).containsExactlyElementsIn(model.window)
          .inOrder();
      assertThat(order(miniature, Miniature.PROBATION)).containsExactlyElementsIn(model.probation)
          .inOrder();
      assertThat(order(miniature, Miniature.PROTECTED))
          .containsExactlyElementsIn(model.protectedRegion).inOrder();
      assertThat(hits).isGreaterThan(0);
    }
  }

  @Test
  void record_fillsBeforeEvicting() {
    // a miniature takes its slots in order until full, then each miss evicts exactly one entry
    var miniature = new Miniature(/* maximum= */ 10, /* windowMaximum= */ 2,
        /* protectedMaximum= */ 6);
    var sketch = new FrequencySketch();
    sketch.ensureCapacity(10);
    for (int i = 0; i < 10; i++) {
      int mixed = FrequencySketch.spread(i) & Miniature.MIX_MASK;
      assertThat(miniature.record(mixed, sketch, /* draw= */ 1)).isFalse();
      assertThat(miniature.size).isEqualTo(i + 1);
      assertThat(miniature.free).isEqualTo(i + 1);
    }
    for (int i = 10; i < 100; i++) {
      int mixed = FrequencySketch.spread(i) & Miniature.MIX_MASK;
      assertThat(miniature.record(mixed, sketch, /* draw= */ 1)).isFalse();
      assertThat(miniature.size).isEqualTo(10);
      assertMiniature(miniature);
    }
  }

  @Test
  void inverseMix_isMultiplicativeInverse() {
    long product = Integer.toUnsignedLong(SAMPLE_MIX)
        * Integer.toUnsignedLong(Miniature.INVERSE_MIX);
    assertThat((int) product).isEqualTo(1);
  }

  /** Returns the region's hashes from least to most recently used. */
  private static List<Integer> order(Miniature miniature, int region) {
    var hashes = new ArrayList<Integer>();
    int sentinel = miniature.sentinel(region);
    for (int slot = miniature.next(sentinel); slot != sentinel; slot = miniature.next(slot)) {
      hashes.add(miniature.hash(slot));
    }
    return hashes;
  }

  static Stream<Arguments> geometries() {
    return Stream.of(
        arguments(2, 1, 0),
        arguments(10, 1, 7),
        arguments(10, 8, 1),
        arguments(64, 1, 50),
        arguments(64, 51, 0),
        arguments(64, 63, 0),
        arguments(85, 17, 50),
        arguments(128, 26, 76),
        arguments(128, 127, 0),
        arguments(170, 34, 100),
        arguments(252, 3, 199),
        arguments(252, 202, 0),
        arguments(252, 249, 0));
  }

  /**
   * A stream mixing a skewed hot set, a loop longer than the miniature, and one-time keys. A
   * clustered stream gives its keys hashes that share low bits, so they collide in the table and
   * deletions shift long runs.
   */
  private static final class Workload {
    final boolean clustered;
    final Random random;
    final int maximum;
    int loop;
    int fresh;

    Workload(int maximum, boolean clustered) {
      this.random = new Random(maximum);
      this.clustered = clustered;
      this.maximum = maximum;
      this.fresh = Integer.MAX_VALUE;
    }

    int next() {
      double choice = random.nextDouble();
      int key;
      if (choice < 0.5) {
        double skewed = random.nextDouble();
        key = (int) (skewed * skewed * skewed * (4 * maximum));
      } else if (choice < 0.8) {
        key = 4 * maximum + (loop++ % (3 * maximum));
      } else {
        key = fresh--;
      }
      int raw = clustered ? ((key << 8) | (key & 3)) : FrequencySketch.spread(key);
      return raw & Miniature.MIX_MASK;
    }
  }

  /** The cache's eviction policy over linked sets, with unit-weight entries. */
  private static final class Model {
    final LinkedHashSet<Integer> protectedRegion = new LinkedHashSet<>();
    final LinkedHashSet<Integer> probation = new LinkedHashSet<>();
    final LinkedHashSet<Integer> window = new LinkedHashSet<>();
    final int protectedMaximum;
    final int windowMaximum;
    final int maximum;

    Model(int maximum, int windowMaximum, int protectedMaximum) {
      this.protectedMaximum = protectedMaximum;
      this.windowMaximum = windowMaximum;
      this.maximum = maximum;
    }

    boolean record(int hash, FrequencySketch sketch, int draw) {
      Integer key = hash;
      if (window.remove(key)) {
        window.add(key);
        return true;
      } else if (protectedRegion.remove(key)) {
        protectedRegion.add(key);
        return true;
      } else if (probation.remove(key)) {
        if (protectedMaximum == 0) {
          probation.add(key);
          return true;
        }
        protectedRegion.add(key);
        if (protectedRegion.size() > protectedMaximum) {
          Integer demoted = protectedRegion.iterator().next();
          protectedRegion.remove(demoted);
          probation.add(demoted);
        }
        return true;
      }

      window.add(key);
      if (window.size() > windowMaximum) {
        Integer candidate = window.iterator().next();
        window.remove(candidate);
        probation.add(candidate);
        if ((window.size() + probation.size() + protectedRegion.size()) > maximum) {
          Integer victim = probation.iterator().next();
          probation.remove(admit(candidate, victim, sketch, draw) ? victim : candidate);
        }
      }
      return false;
    }

    static boolean admit(int candidate, int victim, FrequencySketch sketch, int draw) {
      if (candidate == victim) {
        return false;
      }
      int candidateFreq = sketch.frequencyByHash(candidate);
      int victimFreq = sketch.frequencyByHash(victim);
      return (candidateFreq > victimFreq)
          || ((candidateFreq >= ADMIT_HASHDOS_THRESHOLD) && ((draw & 127) == 0));
    }
  }
}
