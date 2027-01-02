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
   * Callers sample keys whose mixed hash (hash * SAMPLE_MIX) falls below a threshold of at most
   * 2^26 (sampling rate <= 1/64). Storing that 26-bit mixed hash leaves the upper bits free for the
   * 2-bit region tag, while preserving the full 32-bit sketch hash losslessly via INVERSE_MIX
   * whenever an admission contest queries the sketch.
   *
   * Capping the capacity at 252 leaves 253 entry slots (including one spare slot held during an
   * eviction) plus 3 region sentinels, so every index fits in an unsigned byte. Each slot's
   * previous and next links pack into a single short, and a linear-probing byte table (steady-state
   * load <= 2/3, transient load <= 3/4 before eviction so at least one bucket stays empty, storing
   * slot + 1 with 0 for empty) maps a mixed hash to its slot with backward-shift deletion. Each
   * region is a circular doubly linked list whose sentinel follows the slots, with the least
   * recently used entry after the sentinel. Nothing is allocated after construction.
   *
   * An admission contest reads both entries' estimates from the sketch when it is held, as the
   * cache's does. An estimate kept from an entry's latest request lacks the increments that other
   * keys' collisions add while the entry waits in probation, so on a heavily loaded sketch a copy
   * would admit candidates that the cache rejects.
   */

  /** The largest capacity that unsigned 8-bit slot links (with 1 spare + 3 sentinels) address. */
  static final int MAXIMUM_CAPACITY = (1 << Byte.SIZE) - 4;
  /** The width of a sampled mixed hash (sampling rate <= 1/64 implies mixed < 2^26). */
  static final int MIX_BITS = 26;
  static final int MIX_MASK = (1 << MIX_BITS) - 1;
  static final int REGION_SHIFT = MIX_BITS;
  /** Multiplicative inverse of {@code MiniatureClimber.SAMPLE_MIX} modulo 2^32. */
  static final int INVERSE_MIX = 0x144cbc89;

  static final int WINDOW = 0;
  static final int PROBATION = 1;
  static final int PROTECTED = 2;

  static final int LINK_MASK = (1 << Byte.SIZE) - 1;
  static final int NEXT_SHIFT = Byte.SIZE;

  final int protectedMaximum;
  final int windowMaximum;
  final int maximum;

  final byte[] table;
  final short[] nodes;
  final int[] entries;

  int protectedSize;
  int windowSize;
  int size;
  /** The slot that the next new entry takes. */
  int free;

  Miniature(int maximum, int windowMaximum, int protectedMaximum) {
    requireArgument((maximum >= 2) && (maximum <= MAXIMUM_CAPACITY));
    requireArgument((windowMaximum > 0) && (protectedMaximum >= 0)
        && (((windowMaximum + protectedMaximum) < maximum)
            || ((protectedMaximum == 0) && (windowMaximum == maximum))));
    this.protectedMaximum = protectedMaximum;
    this.windowMaximum = windowMaximum;
    this.maximum = maximum;

    int slots = maximum + 1;
    entries = new int[slots];
    nodes = new short[slots + 3];
    table = new byte[ceilingPowerOfTwo(maximum + (maximum >>> 1) + 1)];
    for (int sentinel = slots; sentinel < nodes.length; sentinel++) {
      nodes[sentinel] = (short) (sentinel | (sentinel << NEXT_SHIFT));
    }
  }

  /**
   * Records a request for the key with this sampled mixed hash.
   *
   * @param mixed the key's {@code hash * SAMPLE_MIX}, which must fit in {@link #MIX_BITS} bits
   * @param sketch the cache's frequency sketch, having counted this request
   * @param draw a random value shared by every miniature that replays this request
   * @return whether the key was present
   */
  boolean record(int mixed, FrequencySketch sketch, int draw) {
    requireArgument((mixed >>> MIX_BITS) == 0);
    int slot = indexOf(mixed);
    if (slot < 0) {
      onMiss(mixed, sketch, draw);
      return false;
    } else {
      onHit(slot);
      return true;
    }
  }

  /** Moves the entry to its region's most recent position, promoting it out of probation. */
  private void onHit(int slot) {
    int region = region(slot);
    unlink(slot);
    if ((region != PROBATION) || (protectedMaximum == 0)) {
      append(slot, region);
    } else {
      append(slot, PROTECTED);
      protectedSize++;
      if (protectedSize > protectedMaximum) {
        int demoted = first(PROTECTED);
        unlink(demoted);
        append(demoted, PROBATION);
        protectedSize--;
      }
    }
  }

  /** Adds the entry to the window and, once full, evicts the entry that admission rejects. */
  private void onMiss(int mixed, FrequencySketch sketch, int draw) {
    int slot = free;
    entries[slot] = mixed;
    insert(slot, mixed);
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
    int victimFreq = sketch.frequencyByHash(hash(victim));
    int candidateFreq = sketch.frequencyByHash(hash(candidate));
    return (candidateFreq > victimFreq)
        || ((candidateFreq >= ADMIT_HASHDOS_THRESHOLD) && ((draw & 127) == 0));
  }

  /** Returns the slot holding the mixed hash, or -1 if absent. */
  private int indexOf(int mixed) {
    int mask = table.length - 1;
    for (int i = mixed & mask; ; i = (i + 1) & mask) {
      int entry = table[i] & LINK_MASK;
      if (entry == 0) {
        return -1;
      } else if (mixed(entry - 1) == mixed) {
        return entry - 1;
      }
    }
  }

  /** Adds the slot at the end of its mixed hash's probe sequence. */
  private void insert(int slot, int mixed) {
    int mask = table.length - 1;
    @Var int i = mixed & mask;
    while (table[i] != 0) {
      i = (i + 1) & mask;
    }
    table[i] = (byte) (slot + 1);
  }

  /** Removes the slot, shifting back the entries whose probe sequences pass over its bucket. */
  private void delete(int slot) {
    int mask = table.length - 1;
    int target = slot + 1;
    @Var int hole = entries[slot] & mask;
    while ((table[hole] & LINK_MASK) != target) {
      hole = (hole + 1) & mask;
    }
    for (int i = (hole + 1) & mask; table[i] != 0; i = (i + 1) & mask) {
      int home = entries[(table[i] & LINK_MASK) - 1] & mask;
      if (((i - home) & mask) >= ((i - hole) & mask)) {
        table[hole] = table[i];
        hole = i;
      }
    }
    table[hole] = 0;
  }

  /** Returns the key's 26-bit mixed hash stored in the slot. */
  int mixed(int slot) {
    return entries[slot] & MIX_MASK;
  }

  /** Reconstructs the key's exact 32-bit frequency sketch hash stored in the slot. */
  int hash(int slot) {
    return mixed(slot) * INVERSE_MIX;
  }

  /** Returns the region's sentinel slot. */
  int sentinel(int region) {
    return entries.length + region;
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
    return entries[slot] >>> REGION_SHIFT;
  }

  /** Links the slot at the region's most recently used position. */
  private void append(int slot, int region) {
    int sentinel = sentinel(region);
    int last = prev(sentinel);
    nodes[last] = (short) ((nodes[last] & LINK_MASK) | (slot << NEXT_SHIFT));
    nodes[slot] = (short) ((sentinel << NEXT_SHIFT) | last);
    nodes[sentinel] = (short) ((nodes[sentinel] & (LINK_MASK << NEXT_SHIFT)) | slot);
    entries[slot] = (region << REGION_SHIFT) | (entries[slot] & MIX_MASK);
  }

  /** Unlinks the slot from its region. */
  private void unlink(int slot) {
    int before = prev(slot);
    int after = next(slot);
    nodes[before] = (short) ((nodes[before] & LINK_MASK) | (after << NEXT_SHIFT));
    nodes[after] = (short) ((nodes[after] & (LINK_MASK << NEXT_SHIFT)) | before);
  }
}
