module

public import ReceiveBufferProofs.StoreAndInsert
import all FictionetCore.Groups.byte_stream_Choice
import all FictionetCore.Groups.byte_stream_Choice_Insts_CoreCmpEq_assert_fields_are_eq
import all FictionetCore.Groups.byte_stream_Choice_Insts_CoreCmpPartialEqChoice_eq
import all FictionetCore.Groups.byte_stream_OnConflict
import all FictionetCore.Groups.byte_stream_OnConflict_Insts_CoreCmpPartialEqOnConflict_eq
import all FictionetCore.Groups.byte_stream_OnOverflow
import all FictionetCore.Groups.byte_stream_OnOverflow_Insts_CoreCmpPartialEqOnOverflow_eq
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_readable
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_skip
import all FictionetCore.Groups.byte_stream_Refusal
import all FictionetCore.Groups.byte_stream_Refusal_Insts_CoreCmpPartialEqRefusal_eq

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open ReceiveBufferFacts (pos HeadOk overlapOf)

namespace ReceiveBufferProofs

variable {N W : Usize}

/-! ## Reading and taking -/

/-- How many bytes a read of `n` covers: `min n readable_len`. -/
theorem count_spec (b : byte_stream.ReceiveBuffer N W) (n : U64) :
    ∃ c : Usize, (if n < UScalar.cast .U64 b.readable_len then ok (UScalar.cast .Usize n) else ok b.readable_len) =
      ok c ∧ c.val = min n.val b.readable_len.val := by
  split
  · rename_i h
    have hlt : n.val < b.readable_len.val := by have := (UScalar.lt_equiv _ _).mp h; rw [wide] at this; exact this
    refine ⟨_, rfl, ?_⟩
    rw [narrow n (by have := b.readable_len.hBounds; scalar_tac)]
    omega
  · rename_i h
    have hge : b.readable_len.val ≤ n.val := by
      have : ¬ n.val < (UScalar.cast .U64 b.readable_len).val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
      rw [wide] at this; omega
    exact ⟨_, rfl, by omega⟩

theorem cell_some_eq (b : byte_stream.ReceiveBuffer N W) (j : Nat) (x : UInt8) (h : cell b j = some x) :
    x = conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  unfold cell at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The first `k` readable bytes are the bytes in the ring slots from the head
on. -/
theorem run_take (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (k : Nat) (hk : k ≤ b.readable_len.val) :
    (ByteStream.ReceiveBuffer.leadingRun (view b).slots).take k =
      (List.range k).map fun j => conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_map]
  by_cases hj : j < k
  · rw [ite_eq_left hj, List.getElem?_range hj, Option.map_some]
    have hlt : j < (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
      rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]; omega
    have h := ReceiveBufferFacts.getElem?_of_lt_leadingRun (view b).slots j hlt
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j (by omega)
    rw [view_slot, ite_eq_left (by have := ready_le b hv; omega), hx] at h
    simp only [Option.some.injEq] at h
    rw [List.getElem?_eq_getElem hlt, ← h, cell_some_eq b j x hx]
  · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]
    rfl

theorem slice_eq_range (l : List U8) (start stop : Nat) (h1 : start ≤ stop) (h2 : stop ≤ l.length) :
    l.slice start stop = (List.range (stop - start)).map fun j => l.getD (start + j) 0#u8 := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < stop - start
  · rw [List.getElem?_range hj, List.getElem?_slice _ _ _ _ ⟨h2, by omega⟩, Option.map_some,
      List.getElem?_eq_getElem (by omega), getD_eq _ _ _ (by omega)]
  · have h3 : (List.range (stop - start))[j]? = none := List.getElem?_eq_none (by simp; omega)
    have h4 : (l.slice start stop)[j]? = none := List.getElem?_eq_none (by rw [List.slice_length]; omega)
    rw [h3, h4]
    rfl

theorem readable_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (n : U64) :
    ∃ x y, byte_stream.ReceiveBuffer.readable b n = ok (x, y) ∧
      (x.val ++ y.val).map conv = ((view b).take n.val).1 := by
  rw [ReceiveBufferFacts.take_fst, ← hv.ready]
  obtain ⟨c, hc, hcv⟩ := count_spec b n
  rw [← hcv, run_take b hv c.val (by omega)]
  have hr := ready_le b hv
  have hh := head_le b hv
  have hbl : b.bytes.val.length = N.val := b.bytes.property
  unfold byte_stream.ReceiveBuffer.readable
  simp only [lift, bind_ok, hc]
  obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
  simp only [hroom, bind_ok]
  split
  · rename_i hle
    have hcr : c.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := b.head) (y := c) (by scalar_tac))
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := 0#usize } ((UScalar.le_equiv _ _).mpr (le_refl _))
      ((UScalar.le_equiv _ _).mpr (by simp)))
    refine ⟨x, y, by simp only [he, hx, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (le_refl _) (by simp)]
    simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil, List.map_map]
    rw [show e.val - b.head.val = c.val by omega]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp, pos]
    rw [ite_eq_left (by omega)]
  · rename_i hle
    have hcr : room.val < c.val := by
      have : ¬ c.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := N } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (le_refl _)))
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := room) (by omega))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := d } ((UScalar.le_equiv _ _).mpr (by simp))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    refine ⟨x, y, by simp only [hx, hd, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (by simp) (by simp; omega)]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hj1 : j < room.val
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega),
        List.getElem?_range (by omega)]
      simp only [Option.map_some, pos]
      rw [ite_eq_left (by omega)]
    · by_cases hj2 : j < c.val
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega),
          List.getElem?_range hj2]
        simp only [Option.map_some, List.length_map, List.length_range, pos]
        rw [ite_eq_right (by omega)]
        congr 3
        simp only [show (0#usize).val = 0 from rfl]
        omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        rfl

/-- Freeing the first `c` slots from the head: one stretch, or two when they
wrap. -/
theorem release_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (e2 : U64) (c room : Usize)
    (hcN : c.val ≤ N.val) (hroom : room.val = N.val - b.head.val) :
    ∃ a, (if c ≤ room then byte_stream.ReceiveBuffer.release_run { b with right_edge := e2 } b.head c
      else do
        let self2 ← byte_stream.ReceiveBuffer.release_run { b with right_edge := e2 } b.head room
        let i3 ← c - room
        byte_stream.ReceiveBuffer.release_run self2 0#usize i3) =
        ok { ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a } ∧
      ∀ j, j < N.val → heldAt a (pos N.val b.head.val j) =
        if j < c.val then false else heldAt b.held (pos N.val b.head.val j) := by
  have hh := head_le b hv
  split
  · rename_i hle
    have hcr : c.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨a, ha, hav⟩ := release_run_spec { b with right_edge := e2 } hv.words b.head c (by omega)
    refine ⟨a, ha, fun j hj => ?_⟩
    rw [hav]
    simp only
    by_cases hjc : j < c.val
    · have hp : pos N.val b.head.val j = b.head.val + j := by unfold pos; rw [ite_eq_left (by omega)]
      rw [ite_eq_left hjc, hp]
      simp [show b.head.val ≤ b.head.val + j ∧ b.head.val + j < b.head.val + c.val by omega]
    · rw [ite_eq_right hjc]
      have : ¬ (b.head.val ≤ pos N.val b.head.val j ∧ pos N.val b.head.val j < b.head.val + c.val) := by
        unfold pos; split <;> omega
      simp [this]
  · rename_i hle
    have hcr : room.val < c.val := by
      have : ¬ c.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨a1, ha1, hav1⟩ := release_run_spec { b with right_edge := e2 } hv.words b.head room (by omega)
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := room) (by omega))
    obtain ⟨a2, ha2, hav2⟩ := release_run_spec
      ({ ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a1 }) hv.words 0#usize d
      (by simp only [zero_val]; omega)
    refine ⟨a2, by simp only [ha1, hd, bind_ok, ha2], fun j hj => ?_⟩
    rw [hav2]
    simp only
    rw [hav1]
    simp only [zero_val, Nat.zero_le, true_and, Nat.zero_add]
    by_cases hjc : j < c.val
    · rw [ite_eq_left hjc]
      by_cases hjr : j < room.val
      · have hp : pos N.val b.head.val j = b.head.val + j := by unfold pos; rw [ite_eq_left (by omega)]
        rw [hp]
        simp [show b.head.val ≤ b.head.val + j ∧ b.head.val + j < b.head.val + room.val by omega]
      · have hp : pos N.val b.head.val j = j - room.val := by unfold pos; rw [ite_eq_right (by omega)]; omega
        rw [hp]
        simp [show j - room.val < d.val by omega]
    · rw [ite_eq_right hjc]
      have h1 : ¬ (b.head.val ≤ pos N.val b.head.val j ∧ pos N.val b.head.val j < b.head.val + room.val) := by
        unfold pos; split <;> omega
      have h2 : ¬ pos N.val b.head.val j < d.val := by
        unfold pos; split <;> omega
      simp [h1, h2]

/-- `skip` returns exactly when the moved right edge fits in a `u64`, and
what it returns is the `Valid` buffer the spec's take leaves. -/
theorem skip_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (n : U64) :
    ((∃ b', byte_stream.ReceiveBuffer.skip b n = ok b') ↔
      b.right_edge.val + min n.val b.readable_len.val ≤ U64.max) ∧
    ∀ b', byte_stream.ReceiveBuffer.skip b n = ok b' → Valid b' ∧ view b' = ((view b).take n.val).2 := by
  have fits_of_ok : ∀ r, byte_stream.ReceiveBuffer.skip b n = ok r →
      b.right_edge.val + min n.val b.readable_len.val ≤ U64.max := by
    intro r h
    obtain ⟨c, hc, hcv⟩ := count_spec b n
    unfold byte_stream.ReceiveBuffer.skip at h
    simp only [lift, bind_ok, hc] at h
    obtain ⟨e2, he2, _⟩ := bind_ok_inv h
    have := add_ok_bound he2
    rw [wide, hcv] at this
    exact this
  have made : b.right_edge.val + min n.val b.readable_len.val ≤ U64.max →
      ∃ b', byte_stream.ReceiveBuffer.skip b n = ok b' ∧ Valid b' ∧ view b' = ((view b).take n.val).2 := by
    intro fits
    have hr := ready_le b hv
    have hh := head_le b hv
    have he := hv.edge
    obtain ⟨c, hc, hcv⟩ := count_spec b n
    have hcN : c.val ≤ N.val := by omega
    obtain ⟨e2, he2, he2v⟩ := ok_of_spec (U64.add_spec (x := b.right_edge) (y := UScalar.cast .U64 c)
      (by rw [wide, hcv]; exact fits))
    rw [wide] at he2v
    obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
    obtain ⟨a, hrel, hav⟩ := release_spec b hv e2 c room hcN hroomv
    obtain ⟨h3, hs3, hs3v⟩ := slot_spec
      ({ ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a }) hh c
    obtain ⟨b5, hb5, hb5v⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 c)
      (by rw [wide]; omega))
    rw [wide] at hb5v
    obtain ⟨r6, hr6, hr6v, _⟩ := ok_of_spec (Usize.sub_spec (x := b.readable_len) (y := c) (by omega))
    unfold byte_stream.ReceiveBuffer.skip
    simp only [lift, bind_ok, hc, he2, hroom, hrel, hs3, hb5, hr6]
    refine ⟨_, rfl, ?_⟩
    have hview : view { b with held := a, head := h3, base := b5, right_edge := e2, readable_len := r6 } =
        ((view b).take n.val).2 := by
      rw [ReceiveBufferFacts.take_snd, ← hv.ready, ← hcv]
      apply rb_ext (by simp only [view, hb5v])
      apply List.ext_getElem?
      intro j
      rw [view_slot]
      have hdl : ((view b).slots.drop c.val).length = N.val - c.val := by
        rw [List.length_drop, ← ByteStream.ReceiveBuffer.capacity, view_capacity]
      by_cases hj : j < N.val
      · rw [ite_eq_left hj]
        by_cases hw : c.val + j < N.val
        · rw [List.getElem?_append_left (by omega), List.getElem?_drop, view_slot, ite_eq_left hw]
          simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
          rw [hav _ hw, ite_eq_right (show ¬ (c.val + j < c.val) by omega)]
        · rw [List.getElem?_append_right (by omega), hdl, List.getElem?_replicate, ite_eq_left (by omega)]
          simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
          rw [hav (c.val + j - N.val) (by omega), ite_eq_left (show c.val + j - N.val < c.val by omega)]
          rfl
      · rw [ite_eq_right hj, List.getElem?_eq_none]
        rw [List.length_append, hdl, List.length_replicate]
        omega
    refine ⟨⟨hv.words, ?_, ?_, ?_⟩, hview⟩
    · show HeadOk N.val h3.val
      rw [hs3v]; exact ReceiveBufferFacts.headOk_pos hv.head hcN
    · show e2.val = b5.val + N.val
      omega
    · show r6.val = _
      rw [hview, ReceiveBufferFacts.readableLength_take, ← hv.ready, hr6v]
      omega
  refine ⟨⟨fun ⟨r, hr⟩ => fits_of_ok r hr, fun fits => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨r, hr, _⟩ := made fits
    exact ⟨r, hr⟩
  · obtain ⟨r', hr', hv', hview⟩ := made (fits_of_ok r hr)
    rw [hr] at hr'
    simp only [Result.ok.injEq] at hr'
    subst hr'
    exact ⟨hv', hview⟩

/-! ## Derived functions -/

theorem on_conflict_clone_spec (c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCloneClone.clone c = ok c := by rfl

theorem on_conflict_eq_spec (a c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq a c = ok (decide ((choice ⟨a, .Trim⟩).conflict = (choice ⟨c, .Trim⟩).conflict)) := by
  unfold byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq
  cases a <;> cases c <;> simp [choice, byte_stream.OnConflict.read_discriminant]

theorem on_overflow_clone_spec (o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCloneClone.clone o = ok o := by rfl

theorem on_overflow_eq_spec (a o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq a o = ok (decide ((choice ⟨.KeepFirst, a⟩).overflow = (choice ⟨.KeepFirst, o⟩).overflow)) := by
  unfold byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq
  cases a <;> cases o <;> simp [choice, byte_stream.OnOverflow.read_discriminant]

theorem choice_clone_spec (c : byte_stream.Choice) : byte_stream.Choice.Insts.CoreCloneClone.clone c = ok c := by rfl

theorem choice_eq_spec (a c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq a c = ok (decide (choice a = choice c)) := by
  obtain ⟨ac, ao⟩ := a
  obtain ⟨cc, co⟩ := c
  unfold byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq
  rw [on_conflict_eq_spec]
  cases ac <;> cases cc <;> cases ao <;> cases co <;> simp [choice, on_overflow_eq_spec]

theorem choice_assert_fields_are_eq_spec (c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpEq.assert_fields_are_eq c = ok () := by rfl

theorem refusal_clone_spec (r : byte_stream.Refusal) : byte_stream.Refusal.Insts.CoreCloneClone.clone r = ok r := by rfl

theorem refusal_eq_spec (a r : byte_stream.Refusal) :
    byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq a r = ok (decide (refusal a = refusal r)) := by
  unfold byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  cases a <;> cases r <;> simp [refusal, byte_stream.Refusal.read_discriminant]

/-! ## The obligations -/

/-- The translation as a `ByteStream.ReceiveBuffer.Implementation` over
`UInt8`: each operation is the translated function, its numbers converted to
the code's words; a take is `readable` then `skip`. -/
abbrev implementation (N W : Usize) : ByteStream.ReceiveBuffer.Implementation UInt8 where
  Machine := byte_stream.ReceiveBuffer N W
  Input := U64 × Slice U8
  ChoiceInput := byte_stream.Choice
  RefusalOutput := byte_stream.Refusal
  Output := Slice U8 × Slice U8
  Byte := U8
  capacity := N.val
  bound := 2 ^ 62
  create base := (CreditProofs.word base).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.new N W x)
  insert c s x := (Option.ofResult (byte_stream.ReceiveBuffer.insert s c x.1 x.2)).map fun p => (outcome p.1, p.2)
  take s n := (CreditProofs.word n).bind fun x =>
    (Option.ofResult (byte_stream.ReceiveBuffer.readable s x)).bind fun out =>
      (Option.ofResult (byte_stream.ReceiveBuffer.skip s x)).map fun s' => (out, s')
  frontier s := (Option.ofResult (byte_stream.ReceiveBuffer.frontier s)).map (·.val)
  rightEdge s := (Option.ofResult (byte_stream.ReceiveBuffer.impl.right_edge s)).map (·.val)
  window s := (Option.ofResult (byte_stream.ReceiveBuffer.window s)).map (·.val)
  get s p := (CreditProofs.word p).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.get s x)
  view := view
  segment x := segment x.1 x.2
  choice := choice
  refusal := refusal
  bytes out := (out.1.val ++ out.2.val).map conv
  byte := conv

theorem ofResult_some {α : Type} {r : Result α} {a : α} (h : Option.ofResult r = some a) : r = ok a := by
  unfold Option.ofResult at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    exact Result.match.isOk.mp hx
  · cases h

/-- Every buffer the code reaches is `Valid`. -/
theorem reachable_valid (N W : Usize) (s : (implementation N W).Machine) (h : (implementation N W).Reachable s) :
    Valid s := by
  induction h with
  | create hc =>
    rename_i base s
    cases hw : CreditProofs.word base with
    | none => simp [hw] at hc
    | some x =>
      simp only [hw, Option.bind_some] at hc
      exact ((new_spec N W x).2 s (ofResult_some hc)).1
  | insert hr hi ih =>
    rename_i c s x r s'
    obtain ⟨r0, b', hins, hvb, _⟩ := insert_spec s ih c x.1 x.2
    simp only [hins, CreditProofs.ofResult_ok, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]; exact hvb
  | take hr ht ih =>
    rename_i s n out s'
    cases hw : CreditProofs.word n with
    | none => simp [hw] at ht
    | some x =>
      simp only [hw, Option.bind_some] at ht
      cases hrd : Option.ofResult (byte_stream.ReceiveBuffer.readable s x) with
      | none => simp [hrd] at ht
      | some o =>
        simp only [hrd, Option.bind_some] at ht
        cases hsk : Option.ofResult (byte_stream.ReceiveBuffer.skip s x) with
        | none => simp [hsk] at ht
        | some s2 =>
          simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          rw [← ht.2]
          exact ((skip_spec s ih x).2 s2 (ofResult_some hsk)).1

theorem obligations (N W : Usize) (hw : N.val = 64 * W.val) : ByteStream.ReceiveBuffer.Obligations (implementation N W) where
  bound_large := le_refl _
  segments_cover s hstop hlen := by
    simp only [ByteStream.OffsetData.stop] at hstop
    have hoff : s.offset < 2 ^ 64 := by omega
    have hsl : (s.data.map unconv).length ≤ Usize.max := by
      rw [List.length_map]
      unfold ByteStream.ReceiveBuffer.segmentMaximum at hlen
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max_eq, U64.max_eq] <;> omega
    refine ⟨(UScalar.ofNatCore s.offset hoff, Slice.from (s.data.map unconv) hsl), ?_⟩
    show segment _ _ = s
    simp only [segment, Slice.from_val, List.map_map]
    have hid : (conv ∘ unconv) = id := funext conv_unconv
    rw [hid, List.map_id]
    rfl
  choices_cover c := by
    obtain ⟨cc, co⟩ := c
    refine ⟨⟨match cc with | .keepFirst => .KeepFirst | .refuse => .Refuse,
      match co with | .trim => .Trim | .refuse => .Refuse⟩, ?_⟩
    cases cc <;> cases co <;> rfl
  create base h := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := base) (by simp only at h; omega)
    obtain ⟨b, hb⟩ := (new_spec N W x).1.mpr ⟨hw, by rw [hxv, U64.max_eq]; simp only at h; omega⟩
    obtain ⟨_, hview⟩ := (new_spec N W x).2 b hb
    refine ⟨b, by simp [hx, hb], ?_⟩
    show view b = _
    rw [hview, hxv]
  capacity s _ := view_capacity s
  insert c s x hr _ _ := by
    obtain ⟨r, b', hins, _, hm⟩ := insert_spec s (reachable_valid N W s hr) c x.1 x.2
    refine ⟨outcome r, b', by simp [hins], ?_⟩
    split
    · rename_i v heq; rw [heq] at hm; exact hm
    · rename_i e heq; rw [heq] at hm; exact hm
  take s n hr hrange hn := by
    have hv := reachable_valid N W s hr
    simp only at hrange hn
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := n) (by omega)
    obtain ⟨o1, o2, hrd, hbytes⟩ := readable_spec s hv x
    obtain ⟨b', hsk⟩ := (skip_spec s hv x).1.mpr (by rw [hv.edge, U64.max_eq]; omega)
    obtain ⟨_, hview⟩ := (skip_spec s hv x).2 b' hsk
    refine ⟨(o1, o2), b', by simp [hx, hrd, hsk], ?_, ?_⟩
    · show (o1.val ++ o2.val).map conv = _
      rw [hbytes, hxv]
    · show view b' = _
      rw [hview, hxv]
  frontier s hr hrange := by
    have hv := reachable_valid N W s hr
    simp only at hrange
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨f, hf, hfv⟩ := frontier_spec s hv (by rw [U64.max_eq]; omega)
    simp [hf, hfv]
  rightEdge s hr _ := by
    obtain ⟨he, hev⟩ := right_edge_spec s (reachable_valid N W s hr)
    simp [he, hev]
  window s hr _ := by
    obtain ⟨w, hw, hwv⟩ := window_spec s (reachable_valid N W s hr)
    simp [hw, hwv]
  get s p hr _ hp := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := p) (by simp only at hp; omega)
    obtain ⟨o, ho, hov⟩ := get_spec s (reachable_valid N W s hr) x
    refine ⟨o, by simp [hx, ho], ?_⟩
    show o.map conv = _
    rw [hov, hxv]

/-- With at least 4097 slots the code meets RFC 9000 section 7.5 under the
span reading, the one this buffer can meet (`ByteStream.ReceiveBuffer.not_meetsCrypto_count`).
The bitmap layout rounds the smallest concrete capacity up to 4160 slots. -/
theorem crypto_obligations (N W : Usize) (hw : N.val = 64 * W.val)
    (h : ByteStream.ReceiveBuffer.cryptoMinimum + 1 ≤ N.val) :
    ByteStream.ReceiveBuffer.CryptoObligations .span (implementation N W) :=
  { obligations N W hw with meetsCrypto := ByteStream.ReceiveBuffer.meetsCrypto_span N.val h }

#print axioms obligations
#print axioms crypto_obligations

end ReceiveBufferProofs
