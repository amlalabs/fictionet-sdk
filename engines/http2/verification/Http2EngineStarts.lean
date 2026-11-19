import Http2EngineSteps

/-! # The translated constructor starts in the spec's start state

`Http2::new` (engines/http2/src) against `Interface.Config.start`
(`Http2EngineSpec.lean`): for every configuration the constructor returns;
when it gives an engine, that engine is related to the spec's start state,
which meets the spec's memory bound; when it gives none, the spec refuses the
configuration too, or the budgets exceed the documented maxima the engine
allocates within (`MAX_RECORDS`, `MAX_OCTETS`). This is core's `Starts`
shape, with `Valid` the spec's acceptance and those maxima.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineSweep Http2EngineSteps
open Http2Spec Http2Spec.Interface

namespace Http2EngineStarts

/-! ## The allocation loops -/

theorem with_capacity_loop_spec {T : Type} (cap : Usize) :
    ∀ (n : Nat) (slots : alloc.vec.Vec (Option T)) (pos : Usize), cap.val - pos.val = n →
      pos.val ≤ cap.val → slots.val.length + (cap.val - pos.val) ≤ Usize.max →
      ∃ v, fictionet_engine_http2.ring.Ring.with_capacity_loop cap slots pos = ok v ∧
        v.val = slots.val ++ List.replicate (cap.val - pos.val) none := by
  intro n
  induction n with
  | zero =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : ¬ pos < cap := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨slots, rfl, by simp [show cap.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : pos < cap := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec slots none (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by rw [hp1v]; rfl
    simp only [hlt, ↓reduceIte, hs1, hp1, bind_ok]
    obtain ⟨v, hv, hvv⟩ := ih s1 p1 (by omega) (by omega) (by rw [hs1v]; simp; omega)
    refine ⟨v, hv, ?_⟩
    rw [hvv, hs1v, hp1v, List.append_assoc]
    congr 1
    rw [show cap.val - pos.val = (cap.val - (pos.val + 1)) + 1 by omega, List.replicate_succ]
    rfl

theorem ping_limit_eq : fictionet_engine_http2.PING_LIMIT = 8#usize := by
  unfold fictionet_engine_http2.PING_LIMIT; rfl

/-- `ping_order` starts as every slot in order. -/
theorem new_loop_spec :
    ∀ (n : Nat) (v : alloc.vec.Vec Usize) (slot : Usize), 8 - slot.val = n → slot.val ≤ 8 →
      v.val.length ≤ slot.val →
      ∃ w, fictionet_engine_http2.Http2.new_loop v slot = ok w ∧
        w.val.map (·.val) = v.val.map (·.val) ++ List.range' slot.val (8 - slot.val) := by
  intro n
  induction n with
  | zero =>
    intro v slot hn hle hlen
    rw [fictionet_engine_http2.Http2.new_loop]
    have hlt : ¬ slot < fictionet_engine_http2.PING_LIMIT := by
      rw [ping_limit_eq]; intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨v, rfl, by simp [show 8 - slot.val = 0 by omega]⟩
  | succ n ih =>
    intro v slot hn hle hlen
    rw [fictionet_engine_http2.Http2.new_loop]
    have hlt : slot < fictionet_engine_http2.PING_LIMIT := by
      rw [ping_limit_eq]; apply (UScalar.lt_equiv _ _).mpr; simp; omega
    have hmax := usize_max_ge
    obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec v slot (by scalar_tac))
    obtain ⟨s1, hs1, hs1v⟩ := usize_add slot 1#usize (by simp; omega)
    replace hs1v : s1.val = slot.val + 1 := by simpa using hs1v
    simp only [hlt, ↓reduceIte, hv1, hs1, bind_ok]
    obtain ⟨w, hw, hwv⟩ := ih v1 s1 (by omega) (by omega) (by rw [hv1v]; simp; omega)
    refine ⟨w, hw, ?_⟩
    rw [hwv, hv1v, hs1v]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    congr 1
    rw [show 8 - slot.val = (8 - (slot.val + 1)) + 1 by omega, List.range'_succ]

/-- The table's storage: every vector `capacity` long, and the free list
every slot, highest first. -/
theorem streams_loop_spec (cap : Usize) :
    ∀ (n : Nat) (ids : alloc.vec.Vec U32) (records : alloc.vec.Vec RecordOf)
      (content : alloc.vec.Vec Held) (order : alloc.vec.Vec Usize) (free : alloc.vec.Vec Usize)
      (pos : Usize), cap.val - pos.val = n → pos.val ≤ cap.val → ids.val.length = pos.val →
      records.val.length = pos.val → content.val.length = pos.val → order.val.length = pos.val →
      free.val.length = pos.val →
      ∃ ids' records' content' order' free',
        fictionet_engine_http2.streams.Streams.with_capacity_loop cap ids records content order free
          pos = ok (ids', records', content', order', free') ∧
        ids'.val.length = cap.val ∧ records'.val.length = cap.val ∧
        content'.val.length = cap.val ∧ order'.val.length = cap.val ∧
        free'.val.map (·.val) = free.val.map (·.val) ++ (List.range (cap.val - pos.val)).reverse := by
  intro n
  induction n with
  | zero =>
    intro ids records content order free pos hn hle h1 h2 h3 h4 h5
    rw [fictionet_engine_http2.streams.Streams.with_capacity_loop]
    have hlt : ¬ pos < cap := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨_, _, _, _, _, rfl, by omega, by omega, by omega, by omega,
      by simp [show cap.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro ids records content order free pos hn hle h1 h2 h3 h4 h5
    rw [fictionet_engine_http2.streams.Streams.with_capacity_loop]
    have hlt : pos < cap := (UScalar.lt_equiv _ _).mpr (by omega)
    have hcap := cap.hBounds
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec ids 0#u32 (by scalar_tac))
    obtain ⟨sn, hsn⟩ : ∃ s, fictionet_engine_http2.streams.Stream.new = ok s := ⟨_, rfl⟩
    obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec records
      sn (by scalar_tac))
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec content
      ⟨fictionet_engine_http2.octets.NONE, fictionet_engine_http2.octets.NONE, 0#usize, 0#usize⟩
      (by scalar_tac))
    obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec order 0#usize (by scalar_tac))
    obtain ⟨m1, hm1, hm1v⟩ := usize_sub cap 1#usize (by simp; omega)
    replace hm1v : m1.val = cap.val - 1 := by simpa using hm1v
    obtain ⟨d1, hd1, hd1v⟩ := usize_sub m1 pos (by omega)
    obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec free d1 (by scalar_tac))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by simp; scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by simpa using hp1v
    simp only [hlt, ↓reduceIte, hi1, hsn, hr1, hc1, ho1, hm1, hd1, hf1, hp1, bind_ok,
      fictionet_engine_http2.octets.Octets.empty]
    obtain ⟨a1, a2, a3, a4, a5, hrun, e1, e2, e3, e4, e5⟩ := ih i1 r1 c1 o1 f1 p1 (by omega)
      (by omega) (by rw [hi1v]; simp; omega) (by rw [hr1v]; simp; omega)
      (by rw [hc1v]; simp; omega) (by rw [ho1v]; simp; omega) (by rw [hf1v]; simp; omega)
    refine ⟨a1, a2, a3, a4, a5, hrun, e1, e2, e3, e4, ?_⟩
    rw [e5, hf1v, hp1v]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, hd1v, hm1v]
    congr 1
    rw [show cap.val - pos.val = (cap.val - (pos.val + 1)) + 1 by omega, List.range_succ,
      List.reverse_append]
    simp; omega

/-- The free chunk chain links each chunk to the next. -/
theorem arena_loop_spec (chunks : Usize) :
    ∀ (n : Nat) (next : alloc.vec.Vec Usize) (pos : Usize), chunks.val - pos.val = n →
      pos.val ≤ chunks.val → next.val.length = pos.val →
      ∃ next', fictionet_engine_http2.octets.Arena.with_chunks_loop chunks next pos = ok next' ∧
        next'.val.length = chunks.val ∧ (∀ i < chunks.val, i < pos.val → next'.val[i]? = next.val[i]?) ∧
        ∀ i, pos.val ≤ i → i + 1 < chunks.val → (next'.val[i]?).map (·.val) = some (i + 1) := by
  intro n
  induction n with
  | zero =>
    intro next pos hn hle hl
    rw [fictionet_engine_http2.octets.Arena.with_chunks_loop]
    have hlt : ¬ pos < chunks := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨next, rfl, by omega, fun _ _ _ => rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    intro next pos hn hle hl
    rw [fictionet_engine_http2.octets.Arena.with_chunks_loop]
    have hlt : pos < chunks := (UScalar.lt_equiv _ _).mpr (by omega)
    have hcap := chunks.hBounds
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by simp; scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by simpa using hp1v
    have hpush : ∃ v, (if p1 < chunks then alloc.vec.Vec.push next p1
        else alloc.vec.Vec.push next fictionet_engine_http2.octets.NONE) = ok v ∧
        v.val.length = pos.val + 1 ∧ (∀ i < pos.val, v.val[i]? = next.val[i]?) ∧
        (pos.val + 1 < chunks.val → (v.val[pos.val]?).map (·.val) = some (pos.val + 1)) := by
      split
      · rename_i hc
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.Vec.push_spec next p1 (by scalar_tac))
        refine ⟨v, hv, by rw [hvv]; simp [hl], fun i hi => by
          rw [hvv]; simp [List.getElem?_append_left (by omega : i < next.val.length)], fun _ => ?_⟩
        rw [hvv]; simp [hl, hp1v]
      · rename_i hc
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.Vec.push_spec next
          fictionet_engine_http2.octets.NONE (by scalar_tac))
        refine ⟨v, hv, by rw [hvv]; simp [hl], fun i hi => by
          rw [hvv]; simp [List.getElem?_append_left (by omega : i < next.val.length)], fun h => ?_⟩
        exact absurd ((UScalar.lt_equiv _ _).mpr (by omega)) hc
    obtain ⟨v, hv, hvl, hvold, hvnew⟩ := hpush
    simp only [hlt, ↓reduceIte, hp1, hv, bind_ok]
    obtain ⟨w, hw, hwl, hwold, hwnew⟩ := ih v p1 (by omega) (by omega) (by omega)
    refine ⟨w, hw, hwl, fun i hi hip => by rw [hwold i hi (by omega), hvold i hip], fun i h1 h2 => ?_⟩
    by_cases he : i = pos.val
    · subst he; rw [hwold _ (by omega) (by omega)]; exact hvnew h2
    · exact hwnew i (by omega) h2

/-- A chain through chunks each linked to the next is a run of numbers. -/
theorem chain_run (next : List Usize) (k c : Nat)
    (h : ∀ i, c ≤ i → i + 1 < c + k → (next[i]?).map (·.val) = some (i + 1)) :
    chain next k c = List.range' c k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [chain_succ, List.range'_succ]
    congr 1
    cases k with
    | zero => rfl
    | succ k =>
      have hn : nxt next c = c + 1 := by
        unfold nxt; rw [h c (le_refl _) (by omega)]; rfl
      rw [hn]
      exact ih (c + 1) (fun i h1 h2 => h i (by omega) (by omega))

/-! ## The ring: an empty one, and appending -/

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem with_capacity_spec {T : Type} (cap : Usize) :
    ∃ r, fictionet_engine_http2.ring.Ring.with_capacity T cap = ok r ∧ RingHolds r [] ∧
      r.slots.val.length = cap.val := by
  obtain ⟨v, hv, hvv⟩ := with_capacity_loop_spec (T := T) cap cap.val
    (alloc.vec.Vec.with_capacity (Option T) cap) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  refine ⟨⟨v, 0#usize, 0#usize⟩, by simp [fictionet_engine_http2.ring.Ring.with_capacity, hv], ?_, ?_⟩
  · refine ⟨rfl, by simp, ?_, fun i hi => by simp at hi⟩
    by_cases hc : cap.val = 0
    · right; simp [hvv, hc, alloc.vec.Vec.with_capacity]
    · left; simp [hvv, alloc.vec.Vec.with_capacity]; omega
  · simp [hvv, alloc.vec.Vec.with_capacity]

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp

theorem ring_place (n h i : Nat) (hh : h < n) (hi : i < n) :
    (if i < n - h then h + i else i - (n - h)) = (h + i) % n := by
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem place_spec {T : Type} (r : Fifo T) (i : Usize) (hh : r.head.val < r.slots.val.length)
    (hi : i.val < r.slots.val.length) :
    ∃ p : Usize, fictionet_engine_http2.ring.Ring.place r i = ok p ∧
      p.val = (r.head.val + i.val) % r.slots.val.length := by
  unfold fictionet_engine_http2.ring.Ring.place
  obtain ⟨room, hroom, hroomv⟩ := usize_sub (alloc.vec.Vec.len r.slots) r.head
    (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hroomv
  simp only [hroom, bind_ok]
  have hplace := ring_place r.slots.val.length r.head.val i.val hh hi
  have hmax := r.slots.property
  by_cases hlt : i.val < r.slots.val.length - r.head.val
  · have hc : i < room := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨s, hs, hsv⟩ := usize_add r.head i (by have := r.slots.property; omega)
    simp only [hlt, ↓reduceIte] at hplace
    exact ⟨s, by simp only [hc, ↓reduceIte, hs], by rw [hsv, ← hplace]⟩
  · have hc : ¬ i < room := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    obtain ⟨s, hs, hsv⟩ := usize_sub i room (by omega)
    simp only [hlt, ↓reduceIte] at hplace
    exact ⟨s, by simp only [hc, ↓reduceIte, hs], by rw [hsv, ← hplace, hroomv]⟩

/-- Appending to a ring with room: the item goes after the others, the
storage keeps its size and the head stays. -/
theorem push_spec {T : Type} (r : Fifo T) (xs : List T) (y : T) (h : RingHolds r xs)
    (room : xs.length < r.slots.val.length) :
    ∃ r', fictionet_engine_http2.ring.Ring.push r y = ok (true, r') ∧ RingHolds r' (xs ++ [y]) ∧
      r'.slots.val.length = r.slots.val.length ∧ r'.head = r.head := by
  have hh : r.head.val < r.slots.val.length := by
    rcases h.head with hh | hh
    · exact hh
    · omega
  have hlen : r.len.val < r.slots.val.length := by rw [h.len]; exact room
  have hnf : ¬ r.len >= alloc.vec.Vec.len r.slots := by
    intro e; have := (UScalar.le_equiv _ _).mp e; rw [vec_len_val] at this; omega
  obtain ⟨p, hplace, hpv⟩ := place_spec r r.len hh hlen
  have hat : p.val < r.slots.val.length := by rw [hpv]; exact Nat.mod_lt _ (by omega)
  have hmax := r.slots.property
  obtain ⟨l, hl, hlv⟩ := usize_add r.len 1#usize (by simp; omega)
  replace hlv : l.val = r.len.val + 1 := by rw [hlv]; rfl
  have hidx := index_mut_ok r.slots p hat
  have hset : (alloc.vec.Vec.set r.slots p (some y)).val = r.slots.val.set p.val (some y) := by
    simp [alloc.vec.Vec.set_val_eq]
  refine ⟨{ r with slots := alloc.vec.Vec.set r.slots p (some y), len := l }, ?_, ?_, ?_, rfl⟩
  · unfold fictionet_engine_http2.ring.Ring.push
    simp only [hnf, ↓reduceIte, hplace, bind_ok]
    rw [hidx]
    simp [hl]
  · refine ⟨by simp [hlv, h.len], by simp [hset]; omega, by simp [hset]; exact Or.inl hh,
      fun i hi => ?_⟩
    simp only [hset, List.length_set]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlast : i = xs.length
    · subst hlast
      have hp : (r.head.val + xs.length) % r.slots.val.length = p.val := by rw [hpv, h.len]
      rw [hp, List.getElem?_set_self hat]
      simp
    · have hi' : i < xs.length := by omega
      rw [List.getElem?_set_ne]
      · rw [List.getElem_append_left hi']; exact h.items i hi'
      · intro e
        rw [hpv, h.len] at e
        by_cases hb : r.head.val + i < r.slots.val.length <;>
          by_cases hb' : r.head.val + xs.length < r.slots.val.length
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at e; omega
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at e; omega
        · omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  · simp [hset]

/-! ## The constructor's parts -/

/-- An empty table: every slot free, no counts. -/
theorem streams_with_capacity_spec (cap : Usize) (server : Bool) :
    ∃ t, fictionet_engine_http2.streams.Streams.with_capacity cap server = ok t ∧
      Slots t ∧ CountedOver t (order t) ∧ order t = [] ∧ t.server = server ∧
      t.order.val.length = cap.val := by
  obtain ⟨a1, a2, a3, a4, a5, hrun, e1, e2, e3, e4, e5⟩ := streams_loop_spec cap cap.val
    (alloc.vec.Vec.with_capacity U32 cap) (alloc.vec.Vec.with_capacity RecordOf cap)
    (alloc.vec.Vec.with_capacity Held cap) (alloc.vec.Vec.with_capacity Usize cap)
    (alloc.vec.Vec.with_capacity Usize cap) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity])
  simp [alloc.vec.Vec.with_capacity] at e5
  have hfl : a5.val.length = cap.val := by
    have := congrArg List.length e5; simp at this; omega
  have hord : order ⟨a1, a2, a3, a4, 0#usize, a5, cap, server, 0#usize, 0#usize, 0#usize, 0#usize,
      0#usize⟩ = [] := by simp [order]
  refine ⟨⟨a1, a2, a3, a4, 0#usize, a5, cap, server, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩,
    by simp [fictionet_engine_http2.streams.Streams.with_capacity, hrun], ?_, ?_, hord, rfl, e4⟩
  · refine ⟨by simp [e1, e4], by simp [e2, e4], by simp [e3, e4], by simp [hfl, e4], by simp [e4],
      ?_, by simp [hord]⟩
    rw [hord, List.nil_append]
    simp only [freeSlots]
    rw [List.take_of_length_le (by simp [hfl]), e5, e4]
    exact List.reverse_perm _
  · rw [hord]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem arena_chunks_spec (receive streams : Usize) (hr : receive.val ≤ 2 ^ 28)
    (hs : streams.val ≤ 2 ^ 20) :
    ∃ c : Usize, fictionet_engine_http2.arena_chunks receive streams = ok c ∧
      c.val = (receive.val + chunk - 1) / chunk + 2 * streams.val := by
  unfold fictionet_engine_http2.arena_chunks
  rw [chunk_eq]
  have := usize_max_ge
  obtain ⟨i1, hi1, hi1v⟩ := usize_add receive 256#usize (by simp; omega)
  simp at hi1v
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub i1 1#usize (by simp; omega)
  simp at hi2v
  obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec i2 (y := 256#usize) (by simp)
  simp at hi3v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := streams) (by scalar_tac))
  simp at hi4v
  obtain ⟨i5, hi5, hi5v⟩ := usize_add i3 i4 (by rw [hi3v, hi4v]; omega)
  refine ⟨i5, by simp [hi1, hi2, hi3, hi4, hi5], ?_⟩

  rw [hi5v, hi3v, hi4v, hi2v, hi1v]; simp [chunk]

/-- A fresh arena: every chunk free, one chain in order. -/
theorem with_chunks_spec (chunks : Usize) (hc : chunks.val ≤ 2 ^ 23) :
    ∃ A, fictionet_engine_http2.octets.Arena.with_chunks chunks = ok A ∧ ArenaHolds A [] ∧
      A.next.val.length = chunks.val := by
  obtain ⟨nx, hnx, hnxl, -, hnxlink⟩ := arena_loop_spec chunks chunks.val
    (alloc.vec.Vec.with_capacity Usize chunks) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity])
  have := usize_max_ge
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := chunks)
    (y := fictionet_engine_http2.octets.CHUNK) (by rw [chunk_eq]; simp; scalar_tac))
  rw [chunk_eq] at hmv
  obtain ⟨bs, hbs, hbsv, -⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 m rfl)
  have hchain : chain nx.val chunks.val 0 = List.range chunks.val := by
    rw [chain_run nx.val chunks.val 0 (fun i _ h2 => hnxlink i (by simp) (by omega)),
      List.range_eq_range']
  have hbytes : bs.val.length = chunk * nx.val.length := by
    rw [hbsv, hnxl]; simp [hmv, chunk]; ring
  by_cases hz : chunks = 0#usize
  · have hz' : chunks.val = 0 := by rw [hz]; rfl
    refine ⟨⟨bs, nx, fictionet_engine_http2.octets.NONE, chunks⟩, ?_, ⟨hbytes, ?_, fun _ h => by
      simp at h, by rw [hnxl]; exact hc⟩, hnxl⟩
    · unfold fictionet_engine_http2.octets.Arena.with_chunks
      dsimp only
      rw [hnx, bind_ok, hm, bind_ok, hbs, bind_ok]
      simp only [hz, ↓reduceIte]
    · simp [freeChain, hz', hnxl]
  · refine ⟨⟨bs, nx, 0#usize, chunks⟩, ?_, ⟨hbytes, ?_, fun _ h => by simp at h,
      by rw [hnxl]; exact hc⟩, hnxl⟩
    · unfold fictionet_engine_http2.octets.Arena.with_chunks
      dsimp only
      rw [hnx, bind_ok, hm, bind_ok, hbs, bind_ok]
      simp only [hz, ↓reduceIte]
    · simp only [List.flatMap_nil, List.nil_append, freeChain, hnxl]
      rw [show (0#usize).val = 0 from rfl, hchain]

/-- An empty octet ring of `capacity` octets. -/
theorem byte_ring_spec (cap : Usize) :
    ∃ r, fictionet_engine_http2.octets.ByteRing.with_capacity cap = ok r ∧ OctetsHold r [] ∧
      r.bytes.val.length = cap.val := by
  obtain ⟨v, hv, hvv, -⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 cap rfl)
  refine ⟨⟨v, 0#usize, 0#usize⟩, by simp [fictionet_engine_http2.octets.ByteRing.with_capacity, hv],
    ⟨rfl, by simp, ?_, fun i h => by simp at h⟩, by simp [hvv]⟩
  by_cases hc : cap.val = 0
  · right; simp [hvv, hc]
  · left; simp [hvv]; omega

/-- `ByteRing::place`: the storage position `g` octets after the head. -/
theorem byte_place_spec (r : Octets) (g : Usize) (hh : r.head.val < r.bytes.val.length)
    (hg : g.val ≤ r.bytes.val.length) :
    ∃ p : Usize, fictionet_engine_http2.octets.ByteRing.place r g = ok p ∧
      p.val = (r.head.val + g.val) % r.bytes.val.length ∧ p.val < r.bytes.val.length := by
  unfold fictionet_engine_http2.octets.ByteRing.place
  obtain ⟨room, hroom, hroomv⟩ := usize_sub (alloc.vec.Vec.len r.bytes) r.head
    (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hroomv
  simp only [hroom, bind_ok]
  by_cases hlt : g < room
  · have hv := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨p, hp, hpv⟩ := usize_add r.head g (by have := r.bytes.property; omega)
    refine ⟨p, by simp [hlt, hp], ?_, ?_⟩
    · rw [hpv, Nat.mod_eq_of_lt (by omega)]
    · omega
  · have hv := (UScalar.lt_equiv g room).not.mp hlt
    obtain ⟨p, hp, hpv⟩ := usize_sub g room (by omega)
    refine ⟨p, by simp [hlt, hp], ?_, ?_⟩
    · rw [hpv, hroomv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · omega

theorem vec_setSlice_val {α : Type} (v : alloc.vec.Vec α) (i : Nat) (l : List α) :
    (v.setSlice! i l).val = v.val.setSlice! i l := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]

/-- A position `a < 2c` modulo `c`. -/
theorem mod_or (a c : Nat) (h : a < 2 * c) :
    ∃ q, a % c = q ∧ ((a < c ∧ q = a) ∨ (c ≤ a ∧ q = a - c)) := by
  by_cases hc : a < c
  · exact ⟨a, Nat.mod_eq_of_lt hc, Or.inl ⟨hc, rfl⟩⟩
  · refine ⟨a - c, ?_, Or.inr ⟨by omega, rfl⟩⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Appending octets to a ring with room for them (`ByteRing::push`): they
go after the others, in order; the storage keeps its size and the head
stays. -/
theorem byte_push_spec (r : Octets) (bs : List U8) (h : OctetsHold r bs) (d : Slice U8)
    (hroom : bs.length + d.val.length ≤ r.bytes.val.length) :
    ∃ r', fictionet_engine_http2.octets.ByteRing.push r d = ok (true, r') ∧
      OctetsHold r' (bs ++ d.val) ∧ r'.bytes.val.length = r.bytes.val.length ∧
      r'.head = r.head := by
  have hlen := h.len
  have hdl : (Slice.len d).val = d.val.length := by simp
  unfold fictionet_engine_http2.octets.ByteRing.push
  obtain ⟨i, hi, hiv⟩ := usize_sub (alloc.vec.Vec.len r.bytes) r.len (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hiv
  have hnf : ¬ i < Slice.len d := by
    intro e; have := (UScalar.lt_equiv _ _).mp e; omega
  simp only [hi, bind_ok, hnf, ↓reduceIte]
  by_cases hz : Slice.len d = 0#usize
  · have hd : d.val = [] := by
      have := congrArg UScalar.val hz
      exact List.eq_nil_of_length_eq_zero (by rw [← hdl, this]; rfl)
    simp only [hz, ↓reduceIte]
    exact ⟨r, rfl, by simpa [hd] using h, rfl, rfl⟩
  simp only [hz, ↓reduceIte]
  have hdpos : 0 < d.val.length := by
    rcases Nat.eq_zero_or_pos d.val.length with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [hdl, e]; rfl)) hz
    · exact e
  have hcap : 0 < r.bytes.val.length := by omega
  have hh : r.head.val < r.bytes.val.length := by
    rcases h.head with e | e
    · exact e
    · omega
  have hmax := r.bytes.property
  obtain ⟨p, hp, hpv, hplt⟩ := byte_place_spec r r.len hh (by omega)
  obtain ⟨first, hfirst, hfirstv⟩ := usize_sub (alloc.vec.Vec.len r.bytes) p
    (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hfirstv
  obtain ⟨n, hn, hnv⟩ := usize_add r.len (Slice.len d) (by rw [hdl]; omega)
  rw [hdl] at hnv
  have hP : (r.head.val + r.len.val < r.bytes.val.length ∧ p.val = r.head.val + r.len.val) ∨
      (r.bytes.val.length ≤ r.head.val + r.len.val ∧
        p.val = r.head.val + r.len.val - r.bytes.val.length) := by
    obtain ⟨q, hq, hqc⟩ := mod_or (r.head.val + r.len.val) r.bytes.val.length (by omega)
    rw [hpv, hq]; omega
  -- The new storage `v`: the old octets stay where the queue holds them, and
  -- `d` follows the last of them, around the end of storage.
  suffices hv : ∀ v : alloc.vec.Vec U8, v.val.length = r.bytes.val.length →
      (∀ j, j < bs.length → v.val[(r.head.val + j) % r.bytes.val.length]? =
        r.bytes.val[(r.head.val + j) % r.bytes.val.length]?) →
      (∀ k, k < d.val.length → v.val[(r.head.val + r.len.val + k) % r.bytes.val.length]? =
        d.val[k]?) →
      OctetsHold ({ r with bytes := v, len := n } : Octets) (bs ++ d.val) by
    by_cases hfit : Slice.len d ≤ first
    · have hfv : d.val.length ≤ first.val := by have := (UScalar.le_equiv _ _).mp hfit; omega
      obtain ⟨e, he, hev⟩ := usize_add p (Slice.len d) (by rw [hdl]; omega)
      rw [hdl] at hev
      obtain ⟨⟨s, back⟩, hs, hsv, hsl, hback⟩ := ok_of_spec (alloc.vec.Vec.index_mut_Range_spec
        r.bytes { start := p, «end» := e } (by simp; omega) (by simp; omega))
      dsimp only at hback hsl
      have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s d = ok d := by
        simp [core.slice.Slice.copy_from_slice, Slice.len, Slice.length] at hsl ⊢
        omega
      have hb : ∀ s2 : Slice U8, (back s2).val = r.bytes.val.setSlice! p.val s2.val := by
        intro s2; rw [hback, vec_setSlice_val]
      refine ⟨{ r with bytes := back d, len := n }, by simp [hfv, he, hs, hcp, hn, hp, hfirst],
        hv _ ?_ ?_ ?_, ?_, rfl⟩
      · rw [hb]; simp
      · intro j hj
        rw [hb]
        obtain ⟨q, hq, hqc⟩ := mod_or (r.head.val + j) r.bytes.val.length (by omega)
        rw [hq]
        exact List.setSlice!_getElem?_same _ _ _ _ (by omega)
      · intro k hk
        rw [hb]
        obtain ⟨q, hq, hqc⟩ := mod_or (r.head.val + r.len.val + k) r.bytes.val.length (by omega)
        rw [hq, List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
        congr 1; omega
      · rw [hb]; simp
    · have hfv : first.val < d.val.length := by
        have := (UScalar.le_equiv (Slice.len d) first).not.mp hfit; omega
      obtain ⟨⟨s, back⟩, hs, hsv, hsl, hback⟩ := ok_of_spec (alloc.vec.Vec.index_mut_Range_spec
        r.bytes { start := p, «end» := alloc.vec.Vec.len r.bytes } (by simp; omega) (by simp))
      dsimp only at hback hsl
      obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } d
          (by simp; omega))
      dsimp only at hs1v hs1l
      have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 := by
        simp [core.slice.Slice.copy_from_slice, Slice.len, Slice.length] at hsl hs1l ⊢
        omega
      obtain ⟨m, hm, hmv⟩ := usize_sub (Slice.len d) first (by rw [hdl]; omega)
      rw [hdl] at hmv
      have hv1 : (back s1).val = r.bytes.val.setSlice! p.val (d.val.take first.val) := by
        rw [hback, vec_setSlice_val, hs1v]; simp [List.slice]
      have hv1l : (back s1).val.length = r.bytes.val.length := by rw [hv1]; simp
      obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := ok_of_spec
        (alloc.vec.Vec.index_mut_RangeTo_spec (back s1) { «end» := m } (by simp; omega))
      dsimp only at hback1 hs3l
      obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := first } d
          (by simp; omega))
      dsimp only at hs4v hs4l
      have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4 = ok s4 := by
        simp [core.slice.Slice.copy_from_slice, Slice.len, Slice.length] at hs3l hs4l ⊢
        omega
      have hv2 : (back1 s4).val = (back s1).val.setSlice! 0 (d.val.drop first.val) := by
        rw [hback1, hs4v]
      refine ⟨{ r with bytes := back1 s4, len := n }, by
        simp [Nat.not_le.mpr hfv, hs, hs1, hcp1, hm, hs3, hs4, hcp2, hn, hp, hfirst],
        hv _ ?_ ?_ ?_, ?_, rfl⟩
      · rw [hv2]; simp [hv1l]
      · intro j hj
        rw [hv2, hv1]
        obtain ⟨q, hq, hqc⟩ := mod_or (r.head.val + j) r.bytes.val.length (by omega)
        rw [hq, List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega)),
          List.setSlice!_getElem?_same _ _ _ _ (Or.inl (by omega))]
      · intro k hk
        rw [hv2, hv1]
        obtain ⟨q, hq, hqc⟩ := mod_or (r.head.val + r.len.val + k) r.bytes.val.length (by omega)
        rw [hq]
        by_cases hkf : k < first.val
        · rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega)),
            List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp; omega, by omega⟩,
            List.getElem?_take]
          simp only [show q - p.val < first.val by omega, ↓reduceIte]
          congr 1; omega
        · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp; omega, by simp; omega⟩,
            List.getElem?_drop]
          congr 1; omega
      · rw [hv2]; simp [hv1l]
  intro v hvl hold hnew
  refine ⟨by simp [hnv, hlen], by simp [hvl]; omega, by simpa [hvl] using h.head, fun j hj => ?_⟩
  simp only [hvl]
  by_cases hj' : j < bs.length
  · rw [hold j hj', h.items j hj', List.getElem_append_left hj']
  · simp only [List.length_append] at hj
    have := hnew (j - bs.length) (by omega)
    rw [show r.head.val + r.len.val + (j - bs.length) = r.head.val + j by omega] at this
    rw [this, List.getElem_append_right (by omega)]
    simp

theorem cast_usize (v : U64) (h : v.val ≤ 2 ^ 28) : (UScalar.cast .Usize v).val = v.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  omega

theorem settings_valid_spec (v : fictionet_engine_http2.Settings) :
    fictionet_engine_http2.Settings.valid v = ok ((settings v).Valid) := by
  have hw : fictionet_engine_http2.MAX_WINDOW = 2147483647#u32 := by
    unfold fictionet_engine_http2.MAX_WINDOW; rfl
  have h1 : v.header_table_size.val < 2 ^ 32 := by have := v.header_table_size.hBounds; scalar_tac
  have h2 : (v.max_concurrent_streams.map (·.val)).all (· < 2 ^ 32) = true := by
    cases v.max_concurrent_streams with
    | none => rfl
    | some n => have := n.hBounds; simp; scalar_tac
  have h3 : (v.max_header_list_size.map (·.val)).all (· < 2 ^ 32) = true := by
    cases v.max_header_list_size with
    | none => rfl
    | some n => have := n.hBounds; simp; scalar_tac
  have h1' : (settings v).headerTableSize < 2 ^ 32 := h1
  have h2' : (settings v).maxConcurrentStreams.all (· < 2 ^ 32) = true := h2
  have h3' : (settings v).maxHeaderListSize.all (· < 2 ^ 32) = true := h3
  unfold fictionet_engine_http2.Settings.valid
  rw [hw]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Settings.Valid, Bool.and_eq_true, decide_eq_true_eq, h1', h2', h3', and_true,
    UScalar.le_equiv]
  simp [settings, Http2.maxWindow, Http2.minMaxFrameSize, Http2.maxMaxFrameSize, MaxWindow,
    MaxFrame, and_assoc]

theorem u64_add (a b : U64) (h : a.val + b.val ≤ UScalar.max UScalarTy.U64) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val := by
  have := UScalar.add_spec (x := a) (y := b) h
  cases e : a + b <;> simp_all

theorem add3_spec (a b c d : U64) (n : Nat) (h : a.val + b.val + c.val + d.val ≤ 64)
    (e : a.val + b.val + c.val + d.val = n) :
    ∃ k : U64, (do let i ← a + b; let i1 ← i + c; i1 + d) = ok k ∧ k.val = n := by
  have hm : 64 ≤ UScalar.max UScalarTy.U64 := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := u64_add a b (by omega)
  obtain ⟨j, hj, hjv⟩ := u64_add i c (by omega)
  obtain ⟨k, hk, hkv⟩ := u64_add j d (by omega)
  exact ⟨k, by simp [hi, hj, hk], by omega⟩

theorem entry_count_spec (r : fictionet_engine_http2.Role) (v : fictionet_engine_http2.Settings) :
    ∃ k : U64, fictionet_engine_http2.entry_count r v = ok k ∧
      k.val = (Entries (role r) (settings v)).length := by
  unfold fictionet_engine_http2.entry_count
  cases r <;> cases hm : v.max_concurrent_streams <;> cases hl : v.max_header_list_size <;>
    simp only [fictionet_engine_http2.Role.server, bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    (apply add3_spec <;> simp [Entries, role, settings, hm, hl])

/-- A SETTINGS frame carries six octets per entry (RFC 9113 section 6.5.1). -/
theorem settings_payload_length (ack : Bool) (xs : List Http2.Setting) :
    (Http2.Frame.settings ack xs).payload.length = 6 * xs.length := by
  simp only [Http2.Frame.payload]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append, Http2.beBytes, List.length_map,
      Wire.length_beBytes, List.length_cons] at ih ⊢
    omega

theorem initial_spec :
    ∃ s, fictionet_engine_http2.Settings.initial = ok s ∧ settings s = {} :=
  ⟨_, rfl, by simp [settings, Http2.defaultHeaderTableSize, Http2.defaultWindow,
    Http2.minMaxFrameSize]⟩

theorem initial_window_val :
    fictionet_engine_http2.streams.INITIAL_WINDOW.val = InitialWindow := by
  unfold fictionet_engine_http2.streams.INITIAL_WINDOW; rfl

/-! ## The constructor -/

/-- The spec configuration a translated one stands for, with the HPACK
integer limits `hpack` (RFC 7541 section 5.1). The constructor does not read
them: they are the decoder's, and only the decoder obligations fix them
(`Http2EngineCodec.codecLimits`). -/
def config (hpack : Hpack.Limits) (bytes : B → List UInt8) (c : fictionet_engine_http2.Config B) :
    Interface.Config where
  role := role c.role
  ours := settings c.ours
  authorities := c.authorities.val.map (fun p => (bytes p.1, bytes p.2))
  rttMilliseconds := c.rtt_milliseconds.val
  settingsProcessingMilliseconds := c.settings_processing_milliseconds.val
  reservedStreamLimit := c.reserved_stream_limit.val
  queuedOutputLimit := c.queued_output_limit.val
  outstandingSettingsLimit := c.outstanding_settings_limit.val
  fieldBlockLimit := c.field_block_limit.val
  storedStreamLimit := c.stored_stream_limit.val
  receiveBufferLimit := c.receive_buffer_limit.val
  queuedOutputByteLimit := c.queued_output_byte_limit.val
  hpack := hpack

/-- The documented maxima the engine allocates within: record budgets up to
`MAX_RECORDS` (2^20) and octet budgets up to `MAX_OCTETS` (2^28). -/
def Addressable (c : fictionet_engine_http2.Config B) : Prop :=
  c.queued_output_limit.val ≤ 2 ^ 20 ∧ c.stored_stream_limit.val ≤ 2 ^ 20 ∧
    c.outstanding_settings_limit.val ≤ 2 ^ 20 ∧ c.queued_output_byte_limit.val ≤ 2 ^ 28 ∧
    c.receive_buffer_limit.val ≤ 2 ^ 28 ∧ c.field_block_limit.val ≤ 2 ^ 28

/-- What the spec's `initial` accepts. -/
def Usable (c : fictionet_engine_http2.Config B) : Prop :=
  (settings c.ours).Valid = true ∧ 0 < c.queued_output_limit.val ∧
    65535 ≤ c.receive_buffer_limit.val ∧ 36 ≤ c.queued_output_byte_limit.val ∧
    0 < c.outstanding_settings_limit.val

instance (c : fictionet_engine_http2.Config B) : Decidable (Usable c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The constructor's guard, read on numbers. -/
theorem guard_iff (c : fictionet_engine_http2.Config B) :
    ((((((settings c.ours).Valid && decide (0#usize < c.queued_output_limit)) &&
        decide (65535#u64 ≤ c.receive_buffer_limit)) &&
        decide (36#u64 ≤ c.queued_output_byte_limit)) &&
        decide (0#usize < c.outstanding_settings_limit)) &&
        (((((decide (c.queued_output_limit ≤ fictionet_engine_http2.MAX_RECORDS) &&
          decide (c.stored_stream_limit ≤ fictionet_engine_http2.MAX_RECORDS)) &&
          decide (c.outstanding_settings_limit ≤ fictionet_engine_http2.MAX_RECORDS)) &&
          decide (c.queued_output_byte_limit ≤ fictionet_engine_http2.MAX_OCTETS)) &&
          decide (c.receive_buffer_limit ≤ fictionet_engine_http2.MAX_OCTETS)) &&
          decide (c.field_block_limit ≤ fictionet_engine_http2.MAX_OCTETS))) = true ↔
      Usable c ∧ Addressable c := by
  have hrec : fictionet_engine_http2.MAX_RECORDS = 1048576#usize := by
    unfold fictionet_engine_http2.MAX_RECORDS; rfl
  have hoct : fictionet_engine_http2.MAX_OCTETS = 268435456#u64 := by
    unfold fictionet_engine_http2.MAX_OCTETS; rfl
  simp [hrec, hoct, Usable, Addressable, UScalar.lt_equiv, UScalar.le_equiv, and_assoc]

theorem start_eq (hpack : Hpack.Limits) (bytes : B → List UInt8)
    (c : fictionet_engine_http2.Config B) :
    (config hpack bytes c).start =
      if Usable c then some {
          engine := { Initial (role c.role) (settings c.ours) with
            rtt := c.rtt_milliseconds.val
            settingsDelay := c.settings_processing_milliseconds.val
            reservedLimit := c.reserved_stream_limit.val
            settingsLimit := c.outstanding_settings_limit.val }
          authorities := c.authorities.val.map (fun p => (bytes p.1, bytes p.2))
          outputLimit := c.queued_output_limit.val
          blockLimit := c.field_block_limit.val
          streamLimit := c.stored_stream_limit.val
          receiveLimit := c.receive_buffer_limit.val
          outputByteLimit := c.queued_output_byte_limit.val
          wire := [.frame (.settings false
            ((Entries (role c.role) (settings c.ours)).map protocolSetting))] }
        else none := by
  unfold Config.start initial
  by_cases h : Usable c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ?_), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rfl
    · obtain ⟨a, b, d, e, f⟩ := h
      simp only [config, Bool.and_eq_true]
      exact ⟨⟨⟨⟨a, decide_eq_true b⟩, decide_eq_true d⟩, decide_eq_true e⟩, decide_eq_true f⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_), ite_eq_right_of_eq_false _ _ (eq_false h)]
    intro hc
    simp only [config, Bool.and_eq_true] at hc
    exact h ⟨hc.1.1.1.1, of_decide_eq_true hc.1.1.1.2, of_decide_eq_true hc.1.1.2,
      of_decide_eq_true hc.1.2, of_decide_eq_true hc.2⟩

/-- The constructor returns for every configuration. It gives an engine
exactly when the spec starts (`Config.start`) and the budgets are within the
documented maxima; that engine is the spec's start state, which meets the
spec's memory bound. -/
theorem role_server_spec (r : fictionet_engine_http2.Role) :
    fictionet_engine_http2.Role.server r = ok (Http2EngineView.role r == .server) := by
  cases r <;> rfl

/-- The constructor returns for every configuration. It gives an engine
exactly when the spec starts (`Config.start`) and the budgets are within the
documented maxima; that engine is the spec's start state, which meets the
spec's memory bound. -/
theorem starts (hpack : Hpack.Limits) (bytes : B → List UInt8)
    (c : fictionet_engine_http2.Config B) :
    ∃ r, fictionet_engine_http2.Http2.new c = ok r ∧
      (r.isSome ↔ ((config hpack bytes c).start.isSome ∧ Addressable c)) ∧
      ∀ x, r = some x → ∃ a, (config hpack bytes c).start = some a ∧
        Represents bytes x a ∧ Memory.Bounded a := by
  have hstart := start_eq hpack bytes c
  have hguard := guard_iff c
  by_cases hgood : Usable c ∧ Addressable c
  · obtain ⟨hu, hq, hst, hos, hob, hrb, hfb⟩ := hgood
    have hu' := hu
    obtain ⟨hv, hq0, hr0, hb0, hs0⟩ := hu'
    simp only [hu, ↓reduceIte] at hstart
    have hmax := usize_max_ge
    obtain ⟨q, hqc, hqv⟩ : ∃ q : Usize, fictionet_engine_http2.queue_capacity
        c.queued_output_limit c.stored_stream_limit = ok q ∧
        q.val = c.queued_output_limit.val + 2 * (c.stored_stream_limit.val + 4) := by
      unfold fictionet_engine_http2.queue_capacity
      obtain ⟨i, hi, hiv⟩ := usize_add c.stored_stream_limit 4#usize (by simp; omega)
      replace hiv : i.val = c.stored_stream_limit.val + 4 := by rw [hiv]; rfl
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := i)
        (by rw [UScalar.max_USize_eq]; simp; omega))
      replace hjv : j.val = 2 * i.val := by rw [hjv]; rfl
      obtain ⟨k, hk, hkv⟩ := usize_add c.queued_output_limit j (by rw [hjv]; omega)
      refine ⟨k, by simp [hi, hj, hk], ?_⟩
      rw [hkv, hjv, hiv]
    have hobc := cast_usize c.queued_output_byte_limit hob
    have hrbc := cast_usize c.receive_buffer_limit hrb
    have hfbc := cast_usize c.field_block_limit hfb
    obtain ⟨u, hu0, huh, hul⟩ := with_capacity_spec (T := fictionet_engine_http2.Settings)
      c.outstanding_settings_limit
    obtain ⟨u1, hu1, hu1h, hu1l, -⟩ :=
      push_spec u [] c.ours
        huh (by simp [hul]; omega)
    obtain ⟨sr, hsr, hsrh, hsrl⟩ := with_capacity_spec (T := U64) c.outstanding_settings_limit
    obtain ⟨w, hw, hwh, hwl⟩ := with_capacity_spec (T := fictionet_engine_http2.Transmission B) q
    obtain ⟨w1, hw1, hw1h, hw1l, -⟩ :=
      push_spec w [] (fictionet_engine_http2.Transmission.Settings c.ours) hwh
        (by simp [hwl, hqv])
    obtain ⟨k, hk, hkv⟩ := entry_count_spec c.role c.ours
    have hk6 : (Entries (role c.role) (settings c.ours)).length ≤ 6 := by
      cases c.role <;> cases hm : c.ours.max_concurrent_streams <;>
        cases hl : c.ours.max_header_list_size <;> simp [Entries, role, settings, hm, hl]
    obtain ⟨qb, hqb, hqbv⟩ := ok_of_spec (UScalar.mul_spec (x := 6#u64) (y := k)
      (by rw [hkv]; scalar_tac))
    obtain ⟨po, hpo, hpov⟩ := new_loop_spec 8 (alloc.vec.Vec.with_capacity Usize
      fictionet_engine_http2.PING_LIMIT) 0#usize (by simp) (by simp)
      (by simp [alloc.vec.Vec.with_capacity])
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := fictionet_engine_http2.PING_LIMIT)
      (y := c.stored_stream_limit) (by rw [ping_limit_eq, UScalar.max_USize_eq]; simp; omega))
    obtain ⟨pc, hpc, hpcv, -⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 i1 rfl)
    obtain ⟨t, ht, hts, htc, hto, htsv, htl⟩ := streams_with_capacity_spec c.stored_stream_limit
      (Http2EngineView.role c.role == .server)
    obtain ⟨ch, hch, hchv⟩ := arena_chunks_spec (UScalar.cast .Usize c.receive_buffer_limit)
      c.stored_stream_limit (by rw [hrbc]; exact hrb) hst
    obtain ⟨A, hA, hAh, -⟩ := with_chunks_spec ch (by rw [hchv, hrbc]; simp [chunk]; omega)
    obtain ⟨ev, hev, hevh, hevl⟩ := with_capacity_spec (T := fictionet_engine_http2.Event) q
    obtain ⟨br, hbr, hbrh, hbrl⟩ := byte_ring_spec (UScalar.cast .Usize c.queued_output_byte_limit)
    obtain ⟨d32, hd32, hd32v⟩ := UScalar.div_spec (UScalar.cast .Usize c.queued_output_byte_limit)
      (y := 32#usize) (by simp)
    obtain ⟨fl, hfl, hflh, hfll⟩ := with_capacity_spec (T := fictionet_engine_http2.FieldLengths) d32
    obtain ⟨ids, hids, hidsh, -⟩ := with_capacity_spec (T := U32) c.stored_stream_limit
    obtain ⟨bl, hbl, hblh, hbll⟩ := with_capacity_spec (T := U64) q
    obtain ⟨fb, hfbv, -, -⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8
      (UScalar.cast .Usize c.field_block_limit) rfl)
    obtain ⟨s0, hs0i, hs0v⟩ := initial_spec
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.mul_spec (x := 3#usize)
      (y := UScalar.cast .Usize c.queued_output_byte_limit)
      (by rw [hobc, UScalar.max_USize_eq]; simp; omega))
    have hi5' : i5.val = 3 * c.queued_output_byte_limit.val := by rw [hi5v, hobc]; rfl
    obtain ⟨i6, hi6, hi6v⟩ := usize_add i5 128#usize (by rw [hi5']; simp; omega)
    obtain ⟨sc, hsc, -, hscl⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i6 rfl)
    unfold fictionet_engine_http2.Http2.new
    simp only [settings_valid_spec, bind_ok]
    split
    rotate_left
    · rename_i hc
      exact absurd (hguard.mpr ⟨hu, hq, hst, hos, hob, hrb, hfb⟩) hc
    simp only [hqc, lift, hu0, hu1, hsr, hw, hw1, hk, hqb, hpo, hs0i, hi1, hpc, role_server_spec, ht,
      hch, hA, hev, hbr, hd32, hfl, hids, hbl, hfbv, hi5, hi6, hsc, bind_ok]
    refine ⟨_, rfl, ?_, fun x' hx' => ?_⟩
    · rw [hstart]
      exact ⟨fun _ => ⟨rfl, hq, hst, hos, hob, hrb, hfb⟩, fun _ => rfl⟩
    cases hx'
    refine ⟨_, hstart, ?_, (Memory.start_bounded _ _ hstart).1⟩
    exact {
      role := rfl
      slots := hts
      counted := htc
      server := htsv
      records := ⟨FiniteNormal.empty, fun k => by simp [slotOf, hto, Initial, Records.get]⟩
      nondefault := by simp [hto]
      named := by simp [hto]
      tableRoom := htl
      content := ⟨FiniteNormal.empty, fun k => by simp [slotOf, hto, Records.get]; rfl⟩
      arena := by rw [hto]; exact hAh
      contentBytes := by simp [hto]
      localHigh := rfl
      remoteHigh := rfl
      peerSettings := hs0v.symm
      localSettings := hs0v.symm
      unacked := ⟨_, hu1h, rfl, rfl⟩
      stamps := ⟨[], hsrh, rfl⟩
      stampRoom := by rw [hsrl, hu1l, hul]
      waiting := rfl
      sendWindow := initial_window_val.symm
      recvWindow := initial_window_val.symm
      owed := rfl
      prefaceReceived := rfl
      failure := rfl
      goawaySent := rfl
      goawayReceived := rfl
      transportClosed := rfl
      block := rfl
      settingsAcked := rfl
      now := rfl
      rtt := rfl
      settingsDelay := rfl
      firstGoawayAt := rfl
      reservedLimit := rfl
      settingsLimit := rfl
      pingSlots := by
        rw [hpov]; simp [alloc.vec.Vec.with_capacity, PingLimit, List.range_eq_range']
      pingCount := by simp [PingLimit]
      pingRoom := ⟨by rw [hpcv, hi1v, ping_limit_eq]; simp [PingLimit],
        fun slot hs => by
          have hall : ∀ p ∈ (Array.repeat 8#usize
              (⟨0#u64, 0#usize⟩ : fictionet_engine_http2.Ping)).val, p.closed.val = 0 := by
            intro p hp; simp [Array.repeat] at hp; rw [hp]; rfl
          cases e : (Array.repeat 8#usize (⟨0#u64, 0#usize⟩ : fictionet_engine_http2.Ping)).val[slot]? with
          | none => simp
          | some p => simp [hall p (List.mem_of_getElem? e)]⟩
      pings := by simp [Initial]
      pingClosed := by simp [Initial]
      authorities := rfl
      wire := ⟨_, [], [], hw1h, hbrh, hflh, rfl, rfl, ⟨trivial, trivial⟩⟩
      wireFieldsRoom := ⟨by rw [hbrl, hobc], by rw [hfll, hd32v, hobc]; rfl⟩
      events := ⟨[], [], [], [], hevh, hbrh, hflh, hidsh, rfl, rfl⟩
      processFields := ⟨[], hblh, rfl⟩
      fragments := ⟨by simp [fragmentsOf], by simp⟩
      failedEmpty := fun k _ => by simp [Records.get]; rfl
      fragmentsClear := fun _ => rfl
      prefaceDrained := rfl
      outputLimit := rfl
      blockLimit := rfl
      streamLimit := rfl
      receiveLimit := rfl
      outputByteLimit := rfl
      queuedBytes := by
        simp [queuedBytes, transmissionBytes, settings_payload_length, hqbv, hkv]
      queuedRoom := by simp [hqbv, hkv]; omega
      wireRoom := by simp [hw1l, hwl, hqv, queueCapacity]
      eventRoom := by simp [hevl, hqv, queueCapacity]
      blockRoom := by simp [hbll, hqv, queueCapacity]
      noticeRoom := by rw [hbrl, hobc]; exact hob
      limitsRoom := ⟨hq, hst⟩
      outputBytesRoom := hob
      scratchRoom := by
        rw [show sc.val.length = sc.length from rfl, hscl, hi6v, hi5']; simp }
  · refine ⟨none, ?_, ?_, fun x hx => by cases hx⟩
    · unfold fictionet_engine_http2.Http2.new
      simp only [settings_valid_spec, bind_ok]
      split
      · rename_i hc
        exact absurd (hguard.mp hc) hgood
      · rfl
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro hs ha
      apply hgood
      refine ⟨?_, ha⟩
      rw [hstart] at hs
      split at hs
      · assumption
      · cases hs

end Http2EngineStarts
