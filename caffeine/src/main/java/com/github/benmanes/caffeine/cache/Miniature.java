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
import static com.github.benmanes.caffeine.cache.Caffeine.ceilingPowerOfTwo;
import static com.github.benmanes.caffeine.cache.Caffeine.requireArgument;

import com.google.errorprone.annotations.Var;

/**
 * A scaled-down copy of the cache's eviction policy that holds keys by their frequency sketch hash.
 * A miniature has the window, probation, and protected regions at fixed sizes and admits by the
 * cache's own frequency sketch, so replaying the requests for a hash sample of the keys estimates
 * the hit rate that the cache would have with those region sizes [1].
 * <p>
 * [1] Cache Modeling and Optimization using Miniature Simulations
 * https://www.usenix.org/conference/atc17/technical-sessions/presentation/waldspurger
 *
 * @author ben.manes@gmail.com (Ben Manes)
 */
final class Miniature {

  /*
   * Each slot is an int that packs its region's list links and the region, with the key's sketch
   * hash alongside, so a miniature allocates nothing after construction. From the low bits, the int
   * holds the previous and next slots (12 bits each) and the region (2 bits). Each region is a
   * circular doubly-linked list whose sentinel follows the slots, with the least recently used entry
   * after the sentinel. A linear-probing table maps a hash to its slot, and a deletion shifts back
   * the run that follows it so that a lookup ends at the first empty bucket. Keys with equal hashes
   * are indistinguishable, as they are to the sketch. The slot beyond the capacity holds a new entry
   * until the eviction that it causes frees one.
   *
   * An admission contest reads both entries' estimates from the sketch when it is held, as the
   * cache's does. An estimate kept from an entry's latest request lacks the increments that other
   * keys' collisions add while the entry waits in probation, so on a heavily loaded sketch a copy
   * would admit candidates that the cache rejects.
   */

  /** The largest capacity that the 12-bit slot links can address. */
  static final int MAXIMUM_CAPACITY = (1 << 12) - 4;

  static final int WINDOW = 0;
  static final int PROBATION = 1;
  static final int PROTECTED = 2;

  static final int LINK_MASK = (1 << 12) - 1;
  static final int NEXT_SHIFT = 12;
  static final int REGION_SHIFT = 24;

  final int protectedMaximum;
  final int windowMaximum;
  final int maximum;

  final char[] table;
  final int[] hashes;
  final int[] nodes;

  int protectedSize;
  int windowSize;
  int size;
  /** The slot that the next new entry takes. */
  int free;

  Miniature(int maximum, int windowMaximum, int protectedMaximum) {
    requireArgument((maximum > 0) && (maximum <= MAXIMUM_CAPACITY));
    requireArgument((windowMaximum > 0) && (protectedMaximum >= 0)
        && ((windowMaximum + protectedMaximum) < maximum));
    this.protectedMaximum = protectedMaximum;
    this.windowMaximum = windowMaximum;
    this.maximum = maximum;

    int slots = maximum + 1;
    hashes = new int[slots];
    nodes = new int[slots + 3];
    table = new char[ceilingPowerOfTwo(2 * maximum)];
    for (int sentinel = slots; sentinel < nodes.length; sentinel++) {
      nodes[sentinel] = sentinel | (sentinel << NEXT_SHIFT);
    }
  }

  /**
   * Records a request for the key with this hash.
   *
   * @param hash the key's frequency sketch hash
   * @param sketch the cache's frequency sketch, having counted this request
   * @param draw a random value shared by every miniature that replays this request
   * @return whether the key was present
   */
  boolean record(int hash, FrequencySketch sketch, int draw) {
    int slot = indexOf(hash);
    if (slot < 0) {
      onMiss(hash, sketch, draw);
      return false;
    }
    onHit(slot);
    return true;
  }

  /** Moves the entry to its region's most recent position, promoting it out of probation. */
  private void onHit(int slot) {
    int region = region(slot);
    unlink(slot);
    if ((region != PROBATION) || (protectedMaximum == 0)) {
      append(slot, region);
      return;
    }

    append(slot, PROTECTED);
    protectedSize++;
    if (protectedSize > protectedMaximum) {
      int demoted = first(PROTECTED);
      unlink(demoted);
      append(demoted, PROBATION);
      protectedSize--;
    }
  }

  /** Adds the entry to the window and, once full, evicts the entry that admission rejects. */
  private void onMiss(int hash, FrequencySketch sketch, int draw) {
    int slot = free;
    hashes[slot] = hash;
    insert(slot);
    append(slot, WINDOW);
    windowSize++;
    size++;

    if (windowSize > windowMaximum) {
      int candidate = first(WINDOW);
      unlink(candidate);
      append(candidate, PROBATION);
      windowSize--;
      if (size > maximum) {
        free = evict(candidate, sketch, draw);
        return;
      }
    }
    free = size;
  }

  /**
   * Evicts the candidate or the probation victim, whichever admission rejects, and returns its
   * slot. The miniature is full only once the window is, so every eviction has a candidate.
   */
  private int evict(int candidate, FrequencySketch sketch, int draw) {
    int victim = first(PROBATION);
    int evicted = ((victim == candidate) || !admit(candidate, victim, sketch, draw))
        ? candidate
        : victim;
    unlink(evicted);
    delete(evicted);
    size--;
    return evicted;
  }

  /** Returns whether the candidate replaces the victim, as the cache's admission policy decides. */
  private boolean admit(int candidate, int victim, FrequencySketch sketch, int draw) {
    int victimFreq = sketch.frequencyByHash(hashes[victim]);
    int candidateFreq = sketch.frequencyByHash(hashes[candidate]);
    return (candidateFreq > victimFreq)
        || ((candidateFreq >= ADMIT_HASHDOS_THRESHOLD) && ((draw & 127) == 0));
  }

  /** Returns the slot holding the hash, or -1 if absent. */
  private int indexOf(int hash) {
    int mask = table.length - 1;
    for (int i = hash & mask; ; i = (i + 1) & mask) {
      int entry = table[i];
      if (entry == 0) {
        return -1;
      } else if (hashes[entry - 1] == hash) {
        return entry - 1;
      }
    }
  }

  /** Adds the slot at the end of its hash's probe sequence. */
  private void insert(int slot) {
    int mask = table.length - 1;
    @Var int i = hashes[slot] & mask;
    while (table[i] != 0) {
      i = (i + 1) & mask;
    }
    table[i] = (char) (slot + 1);
  }

  /** Removes the slot, shifting back the entries whose probe sequences pass over its bucket. */
  private void delete(int slot) {
    int mask = table.length - 1;
    @Var int hole = hashes[slot] & mask;
    while (table[hole] != (slot + 1)) {
      hole = (hole + 1) & mask;
    }
    for (int i = (hole + 1) & mask; table[i] != 0; i = (i + 1) & mask) {
      int home = hashes[table[i] - 1] & mask;
      if (((i - home) & mask) >= ((i - hole) & mask)) {
        table[hole] = table[i];
        hole = i;
      }
    }
    table[hole] = 0;
  }

  /** Returns the region's sentinel slot. */
  int sentinel(int region) {
    return hashes.length + region;
  }

  /** Returns the region's least recently used slot; the region must not be empty. */
  private int first(int region) {
    return next(sentinel(region));
  }

  /** Returns the slot before this one in its region's list. */
  int prev(int slot) {
    return nodes[slot] & LINK_MASK;
  }

  /** Returns the slot after this one in its region's list. */
  int next(int slot) {
    return (nodes[slot] >>> NEXT_SHIFT) & LINK_MASK;
  }

  /** Returns the region that the slot belongs to. */
  int region(int slot) {
    return nodes[slot] >>> REGION_SHIFT;
  }

  /** Links the slot at the region's most recently used position. */
  private void append(int slot, int region) {
    int sentinel = sentinel(region);
    int last = prev(sentinel);
    nodes[last] = (nodes[last] & ~(LINK_MASK << NEXT_SHIFT)) | (slot << NEXT_SHIFT);
    nodes[slot] = (region << REGION_SHIFT) | (sentinel << NEXT_SHIFT) | last;
    nodes[sentinel] = (nodes[sentinel] & ~LINK_MASK) | slot;
  }

  /** Unlinks the slot from its region. */
  private void unlink(int slot) {
    int before = prev(slot);
    int after = next(slot);
    nodes[before] = (nodes[before] & ~(LINK_MASK << NEXT_SHIFT)) | (after << NEXT_SHIFT);
    nodes[after] = (nodes[after] & ~LINK_MASK) | before;
  }
}
