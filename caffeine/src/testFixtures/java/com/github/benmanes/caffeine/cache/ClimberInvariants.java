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

import static com.github.benmanes.caffeine.cache.WindowClimber.Anchor.RETEST_SETTLE;
import static com.github.benmanes.caffeine.cache.WindowClimber.AuditClock.AUDIT_WAIT_FIRST;
import static com.github.benmanes.caffeine.cache.WindowClimber.AuditClock.AUDIT_WAIT_INITIAL;
import static com.github.benmanes.caffeine.cache.WindowClimber.AuditClock.AUDIT_WAIT_MAX;
import static com.github.benmanes.caffeine.cache.WindowClimber.DensityClimber.RETREAT_COVER;
import static com.github.benmanes.caffeine.cache.WindowClimber.Ladder.PROBE_BACKOFF_INITIAL;
import static com.github.benmanes.caffeine.cache.WindowClimber.Ladder.PROBE_BACKOFF_MAX;
import static com.github.benmanes.caffeine.cache.WindowClimber.Ladder.PROBE_CRASH_ESCALATION;
import static com.github.benmanes.caffeine.cache.WindowClimber.Reading.MAX_STEP_FRACTION;
import static com.github.benmanes.caffeine.cache.WindowClimber.Step.MIN_INITIAL_STEP;
import static com.github.benmanes.caffeine.cache.WindowClimber.Walk.AUDIT_CRASH_PERSISTENCE;
import static com.github.benmanes.caffeine.cache.WindowClimber.Walk.PROBE_WALK_BUDGET;
import static com.google.common.truth.Truth.assertWithMessage;

import java.util.BitSet;

import com.github.benmanes.caffeine.cache.WindowClimber.DensityClimber;
import com.github.benmanes.caffeine.cache.WindowClimber.MiniatureClimber;
import com.github.benmanes.caffeine.cache.WindowClimber.ReactiveClimber;
import com.google.errorprone.annotations.Var;

/**
 * The window climber's state-machine invariants, asserted from the climber alone.
 * <p>
 * Both oracles run this: the fuzzer drives the climber directly, and {@link LocalCacheSubject}
 * validates it through the cache after every operation. They are one definition because the copies
 * had already drifted apart in both directions.
 *
 * @author ben.manes@gmail.com (Ben Manes)
 */
final class ClimberInvariants {

  private ClimberInvariants() {}

  /** Asserts every invariant that holds of the climber at rest between samples. */
  static void assertInvariants(WindowClimber climber, long maximum, boolean weighted) {
    assertWithMessage("counters are non-negative")
        .that(climber.sample.hits).isAtLeast(0);
    assertWithMessage("counters are non-negative")
        .that(climber.sample.misses).isAtLeast(0);
    assertWithMessage("region hits cannot exceed the sample's hits")
        .that(climber.sample.windowHits + climber.sample.probationHits)
        .isAtMost(climber.sample.hits);

    // the cap is a double the climber never truncates, so recomputing it in entries here needs one
    // of headroom. The bound is stricter than the adjudicated reality: a negative policyWeight
    // inflates the transfer loop's quota and carries the excess back, a sanctioned transient that
    // no subject-validated test drives.
    long bound = (long) Math.max(MIN_INITIAL_STEP, (MAX_STEP_FRACTION * maximum)) + 1;
    assertWithMessage("the adjustment honors the maximum step")
        .that(Math.abs(climber.adjustment())).isAtMost(bound);
    assertWithMessage("the step size honors the maximum step")
        .that(Math.abs(climber.tier.step.size)).isAtMost((double) bound);
    assertWithMessage("the step size is finite")
        .that(Double.isFinite(climber.tier.step.size)).isTrue();

    @Var Class<?> tier = ReactiveClimber.class;
    if (MiniatureClimber.appliesTo(maximum, weighted)) {
      tier = MiniatureClimber.class;
    } else if (DensityClimber.appliesTo(maximum)) {
      tier = DensityClimber.class;
    }
    assertWithMessage("the tier is the one bound for this cache")
        .that(climber.tier).isInstanceOf(tier);
    assertWithMessage("the request path samples at the tier's rate")
        .that(climber.sampleThreshold).isEqualTo(climber.tier.sampleThreshold());
    if (climber.tier instanceof MiniatureClimber) {
      assertMiniatureInvariants((MiniatureClimber) climber.tier);
      return;
    }

    var density = (climber.tier instanceof DensityClimber) ? (DensityClimber) climber.tier : null;
    if (density == null) {
      return;
    }

    assertWithMessage("the starvation rung stays within its schedule")
        .that(density.starvation.rung).isAtLeast(1);
    assertWithMessage("the starvation rung stays within its schedule")
        .that(density.starvation.rung).isAtMost(PROBE_BACKOFF_MAX);
    assertWithMessage("the countdown is non-negative")
        .that(density.refractoryLeft).isAtLeast(0);
    assertWithMessage("a retreat's cover stays within its span")
        .that(density.retreatLeft).isAtLeast(0);
    assertWithMessage("a retreat's cover stays within its span")
        .that(density.retreatLeft).isAtMost(RETREAT_COVER);
    assertWithMessage("the refractory countdown is bounded by its own rung")
        .that(density.refractoryLeft).isAtMost(density.starvation.rung);

    var walk = density.walk;
    if (walk != null) {
      assertWithMessage("a walk is bounded by its budget")
          .that(walk.samples).isAtLeast(0);
      assertWithMessage("a walk is bounded by its budget")
          .that(walk.samples).isAtMost(PROBE_WALK_BUDGET);
      assertWithMessage("a below-bar run is adjudicated at the audit persistence")
          .that(walk.belowBarStreak).isAtLeast(0);
      // the streak is incremented before the abort test, and the abort ends the walk, so a walk
      // that is still visible has not yet reached the persistence
      assertWithMessage("a below-bar run is adjudicated at the audit persistence")
          .that(walk.belowBarStreak).isAtMost(AUDIT_CRASH_PERSISTENCE - 1);
      assertWithMessage("a walk's ledger is the one its own layer owns")
          .that(walk.ladder).isSameInstanceAs(walk.isAudit ? density.audit : density.starvation);
      assertWithMessage("a walk's best sample is a window it stood on, or unset")
          .that(walk.bestWindow).isAtLeast(-1L);
      assertWithMessage("a walk's best sample is a window it stood on, or unset")
          .that(walk.bestWindow).isAtMost(maximum);
      assertWithMessage("a walk's best sample carries the rate that position earned")
          .that((walk.bestWindow < 0) == (walk.bestRate < 0.0)).isTrue();
      assertWithMessage("a walk's best rate is a rate")
          .that(walk.bestRate).isAtMost(1.0);
      assertWithMessage("the frozen probation baseline is a density")
          .that(walk.baseProbationDensity).isAtLeast(0.0);
      assertWithMessage("the frozen probation baseline is a density")
          .that(Double.isFinite(walk.baseProbationDensity)).isTrue();
      // it re-expresses that baseline at the live sample's length, so it divides
      assertWithMessage("the frozen sample length is positive")
          .that(walk.baseRequestCount).isGreaterThan(0L);
    }

    assertWithMessage("a ladder's memory is a window or unset")
        .that(density.starvation.farthest).isAtLeast(-1L);
    assertWithMessage("a ladder's memory is a window or unset")
        .that(density.starvation.farthest).isAtMost(maximum);
    // the audit layer's endings are adjudicated by the goal metric and never consult the memory
    assertWithMessage("the audit ladder keeps no memory")
        .that(density.audit.farthest).isEqualTo(-1L);

    assertWithMessage("the audit rung stays within its schedule")
        .that(density.audit.rung).isAtLeast(PROBE_BACKOFF_INITIAL);
    assertWithMessage("the audit rung stays within its schedule")
        .that(density.audit.rung).isAtMost(PROBE_BACKOFF_MAX);
    assertWithMessage("each ledger's crash streak is non-negative")
        .that(density.audit.crashStreak).isAtLeast(0);
    assertWithMessage("each ledger's crash streak is non-negative")
        .that(density.starvation.crashStreak).isAtLeast(0);
    assertWithMessage("each ledger's crash streak saturates once it escalates")
        .that(density.audit.crashStreak).isAtMost(PROBE_CRASH_ESCALATION);
    assertWithMessage("each ledger's crash streak saturates once it escalates")
        .that(density.starvation.crashStreak).isAtMost(PROBE_CRASH_ESCALATION);
    // the schedule's floor is the cold-start calibration seed; every retry after the first
    // audit is floored at the initial refractory by undoProbe
    assertWithMessage("the audit wait stays within its schedule")
        .that(density.auditClock.waitSamples).isAtLeast(AUDIT_WAIT_FIRST);
    assertWithMessage("the audit wait stays within its schedule")
        .that(density.auditClock.waitSamples).isAtMost(AUDIT_WAIT_MAX);
    // The clock may outrun the ladder only once the ladder is exhausted: undoProbe reaches the
    // doubling branch only at the deepest audit rung, and both places that lower the rung (an audit
    // confirm, a resize) reset the wait at the same time. This pins the pulse-train ratchet, which
    // drove the wait to 128 while the rung was still climbing.
    assertWithMessage("the audit clock outruns its ladder only at the deepest rung")
        .that((density.auditClock.waitSamples <= PROBE_BACKOFF_MAX)
            || (density.audit.rung == PROBE_BACKOFF_MAX)).isTrue();
    assertWithMessage("the stillness count is non-negative")
        .that(density.auditClock.stillSamples).isAtLeast(0);
    if (!Double.isNaN(density.auditClock.settledRate)) {
      assertWithMessage("the settled rate is a rate")
          .that(density.auditClock.settledRate).isAtLeast(0.0);
      assertWithMessage("the settled rate is a rate")
          .that(density.auditClock.settledRate).isAtMost(1.0);
    }

    assertWithMessage("the fresh-park shield lives and dies with the park")
        .that((density.anchor.freshLeft == 0) || density.anchor.held).isTrue();
    assertWithMessage("the fresh-park shield stays within its schedule")
        .that(density.anchor.freshLeft).isAtLeast(0);
    assertWithMessage("the fresh-park shield stays within its schedule")
        .that(density.anchor.freshLeft).isAtMost(AUDIT_WAIT_INITIAL);
    assertWithMessage("the veto return budget is non-negative")
        .that(density.anchor.returnLeft).isAtLeast(0);
    assertWithMessage("a walk and a veto return are mutually exclusive")
        .that((walk != null) && density.anchor.returning).isFalse();
    assertWithMessage("an in-progress return implies the park that follows it")
        .that(!density.anchor.returning || density.anchor.held).isTrue();
    assertWithMessage("a walk holds no undo remainder")
        .that((walk == null) || (density.undoRemaining == 0)).isTrue();
    assertWithMessage("a park defends a planted anchor")
        .that(!density.anchor.held || density.anchor.isPlanted()).isTrue();
    assertWithMessage("a retest's settle lives and dies with the claim it judges")
        .that((density.anchor.settleLeft > 0) == (density.anchor.retestClaim >= 0)).isTrue();
    assertWithMessage("a retest's settle stays within its span")
        .that(density.anchor.settleLeft).isAtMost(RETEST_SETTLE);
    assertWithMessage("a retest judges a planted anchor")
        .that((density.anchor.retestClaim < 0) || density.anchor.isPlanted()).isTrue();
    if (density.anchor.retestClaim >= 0) {
      assertWithMessage("a retest's frozen claim is a rate")
          .that(density.anchor.retestClaim).isAtMost(1.0);
    }

    assertWithMessage("the deviation estimate is non-negative and finite")
        .that(density.rates.deviation).isAtLeast(0.0);
    assertWithMessage("the deviation estimate is non-negative and finite")
        .that(Double.isFinite(density.rates.deviation)).isTrue();
    if (!Double.isNaN(density.rates.smoothed)) {
      assertWithMessage("the smoothed rate is a rate")
          .that(density.rates.smoothed).isAtLeast(0.0);
      assertWithMessage("the smoothed rate is a rate")
          .that(density.rates.smoothed).isAtMost(1.0);
    }
    if (density.anchor.isPlanted()) {
      assertWithMessage("the anchor's claim is a rate")
          .that(density.anchor.rate).isAtLeast(0.0);
      assertWithMessage("the anchor's claim is a rate")
          .that(density.anchor.rate).isAtMost(1.0);
    }
  }
  /** Asserts the miniature tier's scoring, fine-tuner state, and each miniature's structure. */
  private static void assertMiniatureInvariants(MiniatureClimber tier) {
    assertWithMessage("the leader is a simulated window")
        .that(tier.leader).isAtLeast(0);
    assertWithMessage("the leader is a simulated window")
        .that(tier.leader).isLessThan(tier.windows.length);
    for (int i = 0; i < tier.misses.length; i++) {
      assertWithMessage("the discounted misses are a finite count")
          .that(tier.misses[i]).isAtLeast(0.0);
      assertWithMessage("the discounted misses are a finite count")
          .that(Double.isFinite(tier.misses[i])).isTrue();
      assertWithMessage("a sample's misses are a count")
          .that(tier.sampleMisses[i]).isAtLeast(0L);
    }
    assertWithMessage("the band fine-tuner's accumulated sample count stays below its period")
        .that(tier.bandSamples).isAtLeast(0);
    assertWithMessage("the band fine-tuner's accumulated sample count stays below its period")
        .that(tier.bandSamples).isLessThan(MiniatureClimber.FINE_TUNE_SAMPLES);
    assertWithMessage("the band fine-tuner's counters are non-negative")
        .that(tier.bandHits).isAtLeast(0L);
    assertWithMessage("the band fine-tuner's counters are non-negative")
        .that(tier.bandWindowHits).isAtLeast(0L);
    assertWithMessage("the band fine-tuner's window hits cannot exceed its total hits")
        .that(tier.bandWindowHits).isAtMost(tier.bandHits);
    assertWithMessage("the band fine-tuner's hits cannot exceed its requests")
        .that(tier.bandHits).isAtMost(tier.bandRequests);
    assertWithMessage("the guard shortfall streak stays below its lock threshold")
        .that(tier.guardShortfall).isAtLeast(0);
    assertWithMessage("the guard shortfall streak stays below its lock threshold")
        .that(tier.guardShortfall).isLessThan(MiniatureClimber.GUARD_SHORTFALL_STREAK);
    if (!Double.isNaN(tier.armBaseRate)) {
      assertWithMessage("the guard baseline is a rate")
          .that(tier.armBaseRate).isAtLeast(0.0);
      assertWithMessage("the guard baseline is a rate")
          .that(tier.armBaseRate).isAtMost(1.0);
    }
    var miniatures = tier.miniatures;
    if (miniatures != null) {
      for (var miniature : miniatures) {
        assertMiniature(miniature);
      }
    }
  }

  /**
   * Asserts that the miniature's regions are well-formed lists whose sizes it tracks, within their
   * maximums, and that its table finds exactly the listed slots.
   */
  static void assertMiniature(Miniature miniature) {
    int slots = miniature.entries.length;
    var listed = new BitSet(slots);
    int[] sizes = new int[3];
    for (int region = 0; region < sizes.length; region++) {
      int sentinel = miniature.sentinel(region);
      @Var int previous = sentinel;
      for (int slot = miniature.next(sentinel); slot != sentinel; slot = miniature.next(slot)) {
        assertWithMessage("a region links only slots").that(slot).isLessThan(slots);
        assertWithMessage("a slot is in one region once").that(listed.get(slot)).isFalse();
        assertWithMessage("a slot records its region")
            .that(miniature.region(slot)).isEqualTo(region);
        assertWithMessage("a slot's unused upper bits remain clear")
            .that(miniature.entries[slot] >>> (Miniature.REGION_SHIFT + 2)).isEqualTo(0);
        assertWithMessage("the links agree in both directions")
            .that(miniature.prev(slot)).isEqualTo(previous);
        listed.set(slot);
        previous = slot;
        sizes[region]++;
      }
      assertWithMessage("the links agree in both directions")
          .that(miniature.prev(sentinel)).isEqualTo(previous);
    }
    assertWithMessage("the window's size is tracked")
        .that(miniature.windowSize).isEqualTo(sizes[Miniature.WINDOW]);
    assertWithMessage("the protected size is tracked")
        .that(miniature.protectedSize).isEqualTo(sizes[Miniature.PROTECTED]);
    assertWithMessage("the size is tracked")
        .that(miniature.size).isEqualTo(listed.cardinality());
    assertWithMessage("the window is within its maximum")
        .that(miniature.windowSize).isAtMost(miniature.windowMaximum);
    assertWithMessage("the protected region is within its maximum")
        .that(miniature.protectedSize).isAtMost(miniature.protectedMaximum);
    assertWithMessage("the miniature is within its maximum")
        .that(miniature.size).isAtMost(miniature.maximum);
    assertWithMessage("the next entry's slot is unused")
        .that(listed.get(miniature.free)).isFalse();

    int mask = miniature.table.length - 1;
    @Var int indexed = 0;
    for (int bucket = 0; bucket < miniature.table.length; bucket++) {
      int entry = miniature.table[bucket] & Miniature.LINK_MASK;
      if (entry == 0) {
        continue;
      }
      int slot = entry - 1;
      indexed++;
      assertWithMessage("the table indexes only listed slots").that(listed.get(slot)).isTrue();
      for (int i = miniature.mixed(slot) & mask; i != bucket; i = (i + 1) & mask) {
        assertWithMessage("a lookup reaches its slot before an empty bucket")
            .that(miniature.table[i] & Miniature.LINK_MASK).isNotEqualTo(0);
      }
    }
    assertWithMessage("the table indexes every listed slot")
        .that(indexed).isEqualTo(miniature.size);
  }

}
