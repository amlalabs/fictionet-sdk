module

public import ReceiveBufferProofs.RunsAndConflicts
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_advance_loop_body
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_insert
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_release_run
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_store
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_store_gaps_loop_body
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_store_run
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_store_words_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open ReceiveBufferFacts (pos HeadOk overlapOf)

namespace ReceiveBufferProofs

variable {N W : Usize}

/-! ## Storing a segment -/

theorem store_gaps_loop_spec (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∀ (m : Nat) (s : byte_stream.ReceiveBuffer N W) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      ∃ bytes, byte_stream.ReceiveBuffer.store_gaps_loop s data fr a n held i = ok { s with bytes := bytes } ∧
        ∀ p, bytes.val.getD p 0#u8 =
          if a.val + i.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false then
            data.val.getD (fr.val + (p - a.val)) 0#u8
          else s.bytes.val.getD p 0#u8 := by
  intro m
  induction m with
  | zero =>
    intro s i hm hle
    unfold byte_stream.ReceiveBuffer.store_gaps_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega), ↓reduceIte,
      bind_ok]
    refine ⟨s.bytes, rfl, fun p => ?_⟩
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro s i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec held i (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hbit : (t &&& 1#u64 = 0#u64) ↔ (UScalar.bv held).getLsbD i.val = false := by
      rw [and_one_eq_zero, htb, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    unfold byte_stream.ReceiveBuffer.store_gaps_loop at ih ⊢
    rw [loop]
    by_cases hz : (UScalar.bv held).getLsbD i.val = false
    · obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := i) (by scalar_tac))
      obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := i) (by scalar_tac))
      have hql : q.val < data.length := by omega
      have hpl : p0.val < N.val := by omega
      have hbody : byte_stream.ReceiveBuffer.store_gaps_loop.body data fr a n held s i =
          ok (ControlFlow.cont ({ s with bytes := s.bytes.set p0 (data.val.getD q.val 0#u8) }, i1)) := by
        simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, lt_of_val_lt hlt, ↓reduceIte, ht, lift, bind_ok,
          hbit.mpr hz, hq, slice_ok data q hql 0#u8, hp0, update_ok s.bytes p0 hpl, hi1]
      simp only [hbody, bind_ok]
      obtain ⟨bytes, hr, hbv⟩ := ih { s with bytes := s.bytes.set p0 (data.val.getD q.val 0#u8) } i1 (by omega)
        (by omega)
      refine ⟨bytes, hr, fun p => ?_⟩
      rw [hbv p]
      have hbl : p0.val < s.bytes.val.length := by rw [s.bytes.property]; exact hpl
      simp only [Array.set_val_eq, getD_set _ _ _ _ _ hbl]
      by_cases hp : p = a.val + i.val
      · subst hp
        rw [ite_eq_right (by omega), ite_eq_left (by rw [hp0v]), ite_eq_left ⟨by omega, by omega, by simpa using hz⟩,
          hqv, show a.val + i.val - a.val = i.val by omega]
      · have hne : p0.val ≠ p := by rw [hp0v]; exact fun h => hp h.symm
        rw [ite_eq_right hne]
        by_cases hin : a.val + i1.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false
        · rw [ite_eq_left hin, ite_eq_left ⟨by omega, hin.2.1, hin.2.2⟩]
        · rw [ite_eq_right hin, ite_eq_right (fun h => hin ⟨by omega, h.2.1, h.2.2⟩)]
    · have hne : ¬ (t &&& 1#u64 = 0#u64) := fun h => hz (hbit.mp h)
      have hbody : byte_stream.ReceiveBuffer.store_gaps_loop.body data fr a n held s i =
          ok (ControlFlow.cont (s, i1)) := by
        simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, lt_of_val_lt hlt, ↓reduceIte, ht, lift, bind_ok, hne,
          hi1]
      simp only [hbody, bind_ok]
      obtain ⟨bytes, hr, hbv⟩ := ih s i1 (by omega) (by omega)
      refine ⟨bytes, hr, fun p => ?_⟩
      rw [hbv p]
      by_cases hp : p = a.val + i.val
      · subst hp
        rw [ite_eq_right (by omega), ite_eq_right (by simp only [Nat.add_sub_cancel_left]; simp [hz])]
      · by_cases hin : a.val + i1.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false
        · rw [ite_eq_left hin, ite_eq_left ⟨by omega, hin.2.1, hin.2.2⟩]
        · rw [ite_eq_right hin, ite_eq_right (fun h => hin ⟨by omega, h.2.1, h.2.2⟩)]

theorem store_gaps_spec (s : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∃ bytes, byte_stream.ReceiveBuffer.store_gaps s data fr a n held = ok { s with bytes := bytes } ∧
      ∀ p, bytes.val.getD p 0#u8 =
        if a.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false then
          data.val.getD (fr.val + (p - a.val)) 0#u8
        else s.bytes.val.getD p 0#u8 := by
  unfold byte_stream.ReceiveBuffer.store_gaps
  obtain ⟨bytes, h, hv⟩ := store_gaps_loop_spec data fr a n held hb hd hn _ s 0#usize rfl (by simp)
  refine ⟨bytes, h, fun p => ?_⟩
  rw [hv p, zero_val, Nat.add_zero]

/-- Physical slot `p` once the bytes of `data` from `fr` on went into the
empty slots among `[start, start + k)`: held bytes stay. -/
def storedAt (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start k p : Nat) : Option U8 :=
  if start ≤ p ∧ p < start + k then
    match slotAt b p with
    | some x => some x
    | none => some (data.getD (fr + (p - start)) 0#u8)
  else slotAt b p

/-- The bytes a store leaves for the run `[start, start + len)`: an empty
slot of the run took the segment's byte, and every other byte stayed. -/
def Stored (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start len : Nat) (bytes : Array U8 N) : Prop :=
  (∀ p, start ≤ p → p < start + len → heldAt b.held p = false →
    bytes.val.getD p 0#u8 = data.getD (fr + (p - start)) 0#u8) ∧
  (∀ p, (¬ (start ≤ p ∧ p < start + len) ∨ heldAt b.held p = true) →
    bytes.val.getD p 0#u8 = b.bytes.val.getD p 0#u8)

theorem store_words_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∀ (m : Nat) (s : byte_stream.ReceiveBuffer N W) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      s.held = b.held → Stored b data.val fr.val start.val k.val s.bytes →
      ∃ bytes, byte_stream.ReceiveBuffer.store_words_loop s data fr start len k =
        ok { s with bytes := bytes } ∧ Stored b data.val fr.val start.val len.val bytes := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s k hm hle hsh hst
  have hsh' : ∀ p, heldAt s.held p = heldAt b.held p := by intro p; rw [hsh]
  unfold byte_stream.ReceiveBuffer.store_words_loop
  rw [loop]
  by_cases hk : k.val < len.val
  · obtain ⟨a, ha, i, hi, n, hn, bit, hbit, wi, hwi, c⟩ := chunk_steps start len k hk hb
    obtain ⟨hn0, hnk, hnw⟩ := chunk_bounds c hk
    have hat := c.at_eq
    have hdl : data.val.length = data.length := rfl
    have hwl : wi.val < W.val := by rw [c.word_eq]; exact word_lt (by rw [c.at_eq]; omega) hw
    obtain ⟨mask, hmask, hmb⟩ := bits_spec bit n (by rw [c.bit_eq]; omega) (by rw [c.bit_eq]; omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := n) (by scalar_tac))
    have hheld : ∀ j, j < n.val → heldAt s.held (a.val + j) =
        (UScalar.bv (s.held.val.getD wi.val 0#u64)).getLsbD (bit.val + j) := by
      intro j hj; rw [heldAt_chunk s.held hnw j hj, c.bit_eq, c.word_eq]
    have hheld' : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p =
        (UScalar.bv (s.held.val.getD wi.val 0#u64)).getLsbD (bit.val + (p - a.val)) := by
      intro p h1 h2
      have := hheld (p - a.val) (by omega)
      rw [show a.val + (p - a.val) = p by omega] at this
      exact this
    /- The bytes after the chunk's write, whichever way it went. -/
    obtain ⟨s1, hs1, bytes, hs1eq, hin, hkeep⟩ : ∃ s1,
        (if s.held.val.getD wi.val 0#u64 &&& mask = 0#u64 then do
          let i3 ← a + n
          let (s0, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s.bytes
              { start := a, «end» := i3 }
          let i4 ← fr + k
          let i5 ← i4 + n
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
              { start := i4, «end» := i5 }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1
          let a1 := index_mut_back s2
          ok { s with bytes := a1 }
        else do
          let i3 ← lift (s.held.val.getD wi.val 0#u64 &&& mask)
          if i3 != mask then do
            let i4 ← fr + k
            let i5 ← s.held.val.getD wi.val 0#u64 >>> bit
            byte_stream.ReceiveBuffer.store_gaps s data i4 a n i5
          else ok s) = ok s1 ∧
        ∃ bytes : Array U8 N, s1 = { s with bytes := bytes } ∧
          (∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = false →
            bytes.val.getD p 0#u8 = data.val.getD (fr.val + k.val + (p - a.val)) 0#u8) ∧
          (∀ p, (¬ (a.val ≤ p ∧ p < a.val + n.val) ∨ heldAt s.held p = true) →
            bytes.val.getD p 0#u8 = s.bytes.val.getD p 0#u8) := by
      split
      · rename_i hz
        have hfree : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = false := by
          intro p h1 h2
          have := (eq_zero_iff_bits _).mp hz (bit.val + (p - a.val)) (by rw [c.bit_eq]; omega)
          rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld' p h1 h2] at this
          simpa [show bit.val ≤ bit.val + (p - a.val) ∧ bit.val + (p - a.val) < bit.val + n.val by omega] using this
        obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := a) (y := n) (by rw [c.at_eq]; scalar_tac))
        obtain ⟨⟨s0, back⟩, hs0, hs0v, hs0l, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
          s.bytes { start := a, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
          ((UScalar.le_equiv _ _).mpr (by simp only; rw [hev, c.at_eq]; omega)))
        obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
        obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.add_spec (x := q) (y := n) (by scalar_tac))
        obtain ⟨s1', hs1', hs1v', hs1l'⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := q, «end» := q2 } data ((UScalar.le_equiv _ _).mpr (show q.val ≤ q2.val by omega))
          (show q2.val ≤ data.length by omega))
        simp only at hs0v hs0l hback hs1v' hs1l'
        obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1'
          (by rw [hs0l, hs1l']; omega))
        have hs1l'' : s1'.val.length = q2.val - q.val := hs1l'
        refine ⟨_, ?_, back s2, rfl, ?_, ?_⟩
        · simp only [he, bind_ok, hs0, uncurry_apply_pair, hq, hq2]
          rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
            { start := q, «end» := q2 } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := q, «end» := q2 } data
            from rfl, hs1']
          simp only [bind_ok, hs2]
        · intro p h1 h2 _
          rw [hback, hs2v, List.getD_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
            ⟨h1, by rw [hs1l'']; omega, by rw [s.bytes.property]; omega⟩, hs1v', List.getElem?_slice _ _ _ _
            ⟨by omega, by omega⟩, ← List.getD_eq_getElem?_getD, hqv]
        · intro p hp
          rcases hp with hp | hp
          · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
          · by_cases hc : a.val ≤ p ∧ p < a.val + n.val
            · rw [hfree p hc.1 hc.2] at hp; cases hp
            · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
      · rename_i hz
        simp only [lift, bind_ok]
        split
        · rename_i hne
          obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
          obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec (s.held.val.getD wi.val 0#u64) bit
            (by rw [c.bit_eq]; omega))
          obtain ⟨bytes, hg, hgv⟩ := store_gaps_spec s data q a n t (by rw [c.at_eq]; omega)
            (by rw [hqv]; omega) (by omega)
          refine ⟨_, by simp only [hq, ht, bind_ok, hg], bytes, rfl, ?_, ?_⟩
          · intro p h1 h2 hh
            have hbit' : (UScalar.bv t).getLsbD (p - a.val) = false := by
              rw [htb, BitVec.getLsbD_ushiftRight, ← hheld' p h1 h2]; exact hh
            rw [hgv p, ite_eq_left ⟨h1, h2, hbit'⟩, hqv]
          · intro p hp
            rw [hgv p]
            rcases hp with hp | hp
            · rw [ite_eq_right (fun h => hp ⟨h.1, h.2.1⟩)]
            · by_cases hc : a.val ≤ p ∧ p < a.val + n.val
              · rw [ite_eq_right]
                intro h
                have := h.2.2
                rw [htb, BitVec.getLsbD_ushiftRight, ← hheld' p hc.1 hc.2, hp] at this
                cases this
              · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
        · rename_i heq
          have heq' : s.held.val.getD wi.val 0#u64 &&& mask = mask :=
            Classical.byContradiction fun h => heq (bne_iff_ne.mpr h)
          have hall : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = true := by
            intro p h1 h2
            have := (eq_iff_bits _ _).mp heq' (bit.val + (p - a.val)) (by rw [c.bit_eq]; omega)
            rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld' p h1 h2] at this
            simpa [show bit.val ≤ bit.val + (p - a.val) ∧ bit.val + (p - a.val) < bit.val + n.val by omega] using this
          refine ⟨s, rfl, s.bytes, rfl, ?_, fun p _ => rfl⟩
          intro p h1 h2 hh
          rw [hall p h1 h2] at hh; cases hh
    simp only [lift, bind_ok] at hs1
    have hbody : byte_stream.ReceiveBuffer.store_words_loop.body data fr start len s k =
        ok (ControlFlow.cont (s1, k1)) := by
      simp only [byte_stream.ReceiveBuffer.store_words_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
        hmask, hwi, index_ok s.held wi hwl 0#u64, lift, bind_ok, hs1, hk1]
    simp only [hbody, bind_ok]
    have hst1 : Stored b data.val fr.val start.val k1.val bytes := by
      refine ⟨fun p h1 h2 hh => ?_, fun p hp => ?_⟩
      · by_cases hpa : p < a.val
        · rw [hkeep p (Or.inl (by omega))]
          exact hst.1 p h1 (by omega) hh
        · rw [hin p (by omega) (by rw [hk1v] at h2; omega) (by rw [hsh' p]; exact hh)]
          congr 1
          omega
      · rcases hp with hp | hp
        · rw [hkeep p (Or.inl (by rw [hk1v] at hp; omega))]
          exact hst.2 p (Or.inl (by omega))
        · rw [hkeep p (Or.inr (by rw [hsh' p]; exact hp))]
          exact hst.2 p (Or.inr hp)
    obtain ⟨r, hr, rest⟩ := ih (len.val - k1.val) (by omega) s1 k1 rfl (by omega)
      (by rw [hs1eq]; exact hsh) (by rw [hs1eq]; exact hst1)
    unfold byte_stream.ReceiveBuffer.store_words_loop at hr
    rw [hs1eq] at hr ⊢
    exact ⟨r, hr, rest⟩
  · simp only [byte_stream.ReceiveBuffer.store_words_loop.body, not_lt_of_val_le (show len.val ≤ k.val by omega),
      ↓reduceIte, bind_ok]
    have hkl : k.val = len.val := by omega
    rw [hkl] at hst
    exact ⟨s.bytes, rfl, hst⟩

theorem store_words_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∃ bytes, byte_stream.ReceiveBuffer.store_words b data fr start len = ok { b with bytes := bytes } ∧
      Stored b data.val fr.val start.val len.val bytes := by
  unfold byte_stream.ReceiveBuffer.store_words
  exact store_words_loop_spec b hw data fr start len hb hd _ b 0#usize rfl (by simp) rfl
    ⟨fun p _ h2 _ => by rw [zero_val] at h2; omega, fun p _ => rfl⟩

/-- The run's bytes as a store leaves them, then the run's bits set: each
slot of the run holds its old byte if it had one, else the segment's. -/
theorem store_mark (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start len : Nat) (bytes : Array U8 N)
    (hst : Stored b data fr start len bytes) (h' : Array U64 W)
    (hh : ∀ p, heldAt h' p = (heldAt b.held p || decide (start ≤ p ∧ p < start + len))) (p : Nat) :
    slotAt { b with bytes := bytes, held := h' } p = storedAt b data fr start len p := by
  unfold slotAt storedAt
  simp only
  rw [hh p]
  by_cases hc : start ≤ p ∧ p < start + len
  · rw [ite_eq_left hc]
    simp only [decide_eq_true hc, Bool.or_true, ↓reduceIte]
    unfold slotAt
    by_cases hb : heldAt b.held p = true
    · rw [ite_eq_left hb, hst.2 p (Or.inr hb)]
    · rw [ite_eq_right hb, hst.1 p hc.1 hc.2 (by simpa using hb)]
  · rw [ite_eq_right hc]
    simp only [decide_eq_false hc, Bool.or_false]
    unfold slotAt
    by_cases hb : heldAt b.held p = true
    · rw [ite_eq_left hb, ite_eq_left hb, hst.2 p (Or.inl hc)]
    · rw [ite_eq_right hb, ite_eq_right hb]

theorem store_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∃ r, byte_stream.ReceiveBuffer.store_run b data fr start len = ok r ∧
      r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
      ∀ p, p < N.val → slotAt r p = storedAt b data.val fr.val start.val len.val p := by
  unfold byte_stream.ReceiveBuffer.store_run
  split
  · rename_i hpos
    have hl : 0 < len.val := by have := (UScalar.lt_equiv _ _).mp hpos; rw [zero_val] at this; exact this
    obtain ⟨x, hx, hxz⟩ := held_bits_spec b hw start len hl hb
    by_cases hz : x = 0#u64
    · have hfree := hxz.mp hz
      have hdl : data.val.length = data.length := rfl
      obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := start) (y := len) (by scalar_tac))
      obtain ⟨⟨s0, back⟩, hs0, hs0v, hs0l, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
        b.bytes { start := start, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
        ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
      obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := len) (by scalar_tac))
      obtain ⟨s1', hs1', hs1v', hs1l'⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := fr, «end» := q2 } data ((UScalar.le_equiv _ _).mpr (show fr.val ≤ q2.val by omega))
        (show q2.val ≤ data.length by omega))
      simp only at hs0v hs0l hback hs1v' hs1l'
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1'
        (by rw [hs0l, hs1l']; omega))
      have hs1l'' : s1'.val.length = q2.val - fr.val := hs1l'
      have hst : Stored b data.val fr.val start.val len.val (back s2) := by
        refine ⟨fun p h1 h2 _ => ?_, fun p hp => ?_⟩
        · rw [hback, hs2v, List.getD_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
            ⟨h1, by rw [hs1l'']; omega, by rw [b.bytes.property]; omega⟩, hs1v', List.getElem?_slice _ _ _ _
            ⟨by omega, by omega⟩, ← List.getD_eq_getElem?_getD]
        · rcases hp with hp | hp
          · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
          · by_cases hc : start.val ≤ p ∧ p < start.val + len.val
            · rw [hfree p hc.1 hc.2] at hp; cases hp
            · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
      obtain ⟨h', hmark, hh'⟩ := mark_spec { b with bytes := back s2 } hw start len hl hb
      refine ⟨{ b with bytes := back s2, held := h' }, ?_, rfl, rfl, rfl, rfl,
        fun p _ => store_mark b data.val fr.val start.val len.val (back s2) hst h' hh' p⟩
      simp only [hx, bind_ok, hz, ↓reduceIte, he, hs0, uncurry_apply_pair, hq2]
      rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
        { start := fr, «end» := q2 } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := fr, «end» := q2 } data
        from rfl, hs1']
      simp only [bind_ok, hs2, hmark]
    · obtain ⟨bytes, hsw, hst⟩ := store_words_spec b hw data fr start len hb hd
      obtain ⟨h', hmark, hh'⟩ := mark_spec { b with bytes := bytes } hw start len hl hb
      refine ⟨{ b with bytes := bytes, held := h' }, ?_, rfl, rfl, rfl, rfl,
        fun p _ => store_mark b data.val fr.val start.val len.val bytes hst h' hh' p⟩
      simp only [hx, bind_ok, hz, ↓reduceIte, hsw, hmark]
  · rename_i h0
    have hl : len.val = 0 := by
      have : ¬ (0#usize).val < len.val := fun h => h0 (lt_of_val_lt h)
      rw [zero_val] at this; omega
    exact ⟨b, rfl, rfl, rfl, rfl, rfl, fun p _ => by unfold storedAt; rw [ite_eq_right (by omega)]⟩

/-- Slot `j` after `count` bytes of `data` from `skip` were put in the slots
from `first` on: held bytes stay, empty slots in range take the segment's. -/
def stored (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first count j : Nat) : Option UInt8 :=
  if first ≤ j ∧ j < first + count then
    match cell b j with
    | some x => some x
    | none => some (conv (data.getD (skip + (j - first)) 0#u8))
  else cell b j

theorem stored_match (o : Option U8) (x : U8) :
    (match o with | some y => some y | none => some x).map conv =
      match o.map conv with | some y => some y | none => some (conv x) := by
  cases o <;> rfl

theorem store_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    ∃ r, byte_stream.ReceiveBuffer.store b data skip first count = ok r ∧
      r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
      ∀ j, j < N.val → cell r j = stored b data.val skip.val first.val count.val j := by
  unfold byte_stream.ReceiveBuffer.store
  obtain ⟨start, hs, hsv⟩ := slot_spec b (head_le b hv) first
  have hsl : start.val ≤ N.val := by
    have := head_le b hv; rw [hsv]; unfold pos; split <;> omega
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := start) (by omega))
  have hpos : ∀ i, i < count.val → pos N.val b.head.val (first.val + i) =
      if i < room.val then start.val + i else i - room.val := by
    intro i hi
    rw [ReceiveBufferFacts.pos_wrap hv.head (by omega), ← hsv, ← hrv]
  /- A slot outside the segment's range is no slot of the segment. -/
  have hout : ∀ j, j < N.val → ¬ (first.val ≤ j ∧ j < first.val + count.val) →
      ∀ i, i < count.val → pos N.val b.head.val j ≠ pos N.val b.head.val (first.val + i) := by
    intro j hj hn i hi h
    exact hn (by have := ReceiveBufferFacts.pos_inj hj (by omega) h; omega)
  simp only [hs, hr, bind_ok]
  split
  · rename_i hle
    have hcr : count.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨r, hrun, h1, h2, h3, h4, hslots⟩ := store_run_spec b hv.words data skip start count (by omega) hd
    refine ⟨r, hrun, h1, h2, h3, h4, fun j hj => ?_⟩
    rw [cell_eq, h1, hslots _ (ReceiveBufferFacts.pos_lt hj)]
    unfold stored storedAt
    by_cases hin : first.val ≤ j ∧ j < first.val + count.val
    · have hp := hpos (j - first.val) (by omega)
      rw [show first.val + (j - first.val) = j by omega, ite_eq_left (by omega)] at hp
      rw [ite_eq_left hin, hp, ite_eq_left (by omega), cell_eq, hp, stored_match,
        show start.val + (j - first.val) - start.val = j - first.val by omega]
    · rw [ite_eq_right hin, cell_eq, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hout j hj hin (pos N.val b.head.val j - start.val) (by omega)
      rw [hpos _ (by omega), ite_eq_left (by omega)]
      omega
  · rename_i hle
    have hcr : room.val < count.val := by
      have : ¬ count.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨s1, hrun1, h1, h2, h3, h4, hslots1⟩ := store_run_spec b hv.words data skip start room (by omega)
      (by omega)
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := room) (by scalar_tac))
    obtain ⟨d, hdd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := count) (y := room) (by omega))
    obtain ⟨r, hrun2, h1', h2', h3', h4', hslots2⟩ := store_run_spec s1 hv.words data q 0#usize d
      (by simp only [zero_val]; omega) (by omega)
    refine ⟨r, by simp only [hrun1, hq, hdd, bind_ok, hrun2], by rw [h1', h1], by rw [h2', h2], by rw [h3', h3],
      by rw [h4', h4], fun j hj => ?_⟩
    rw [cell_eq, h1', h1, hslots2 _ (ReceiveBufferFacts.pos_lt hj)]
    unfold stored
    have hz0 : (0#usize).val = 0 := zero_val
    by_cases hin : first.val ≤ j ∧ j < first.val + count.val
    · rw [ite_eq_left hin, cell_eq]
      have hp := hpos (j - first.val) (by omega)
      rw [show first.val + (j - first.val) = j by omega] at hp
      by_cases hir : j - first.val < room.val
      · rw [ite_eq_left hir] at hp
        unfold storedAt
        rw [hp, ite_eq_right (by omega), hslots1 _ (by omega)]
        unfold storedAt
        rw [ite_eq_left (by omega), stored_match, show start.val + (j - first.val) - start.val = j - first.val by omega]
      · rw [ite_eq_right hir] at hp
        unfold storedAt
        rw [hp, ite_eq_left (by omega), hslots1 _ (by omega)]
        unfold storedAt
        rw [ite_eq_right (by omega), stored_match, show q.val + (j - first.val - room.val - (0#usize).val) = skip.val + (j - first.val)
          by omega]
    · rw [ite_eq_right hin, cell_eq]
      unfold storedAt
      rw [ite_eq_right, hslots1 _ (ReceiveBufferFacts.pos_lt hj)]
      · unfold storedAt
        rw [ite_eq_right]
        rintro ⟨g1, g2⟩
        apply hout j hj hin (pos N.val b.head.val j - start.val) (by omega)
        rw [hpos _ (by omega), ite_eq_left (by omega)]
        omega
      · intro g
        apply hout j hj hin (room.val + pos N.val b.head.val j) (by omega)
        rw [hpos _ (by omega), ite_eq_right (by omega)]
        omega

/-! ## Moving the frontier -/

/-- `cell` reads only the bytes, the held flags and the head. -/
theorem cell_ready (b : byte_stream.ReceiveBuffer N W) (r : Usize) (j : Nat) :
    cell { b with readable_len := r } j = cell b j := rfl

theorem view_ready (b : byte_stream.ReceiveBuffer N W) (r : Usize) :
    view { b with readable_len := r } = view b := rfl

theorem advance_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (hh : b.head.val ≤ N.val) :
    ∀ (m : Nat) (r : Usize), N.val - r.val = m → r.val ≤ N.val → (∀ j, j < r.val → ∃ x, cell b j = some x) →
      ∃ e : Usize, byte_stream.ReceiveBuffer.advance_loop { b with readable_len := r } =
        ok (b.bytes, b.held, b.head, b.base, b.right_edge, e) ∧
        e.val = (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r hm hle hsome
  unfold byte_stream.ReceiveBuffer.advance_loop
  rw [loop]
  have hlen : (view b).slots.length = N.val := by rw [← ByteStream.ReceiveBuffer.capacity, view_capacity]
  by_cases hlt : r.val < N.val
  · obtain ⟨at', hat, hatv⟩ := slot_spec { b with readable_len := r } hh r
    have hatl : at'.val < N.val := by rw [hatv]; exact ReceiveBufferFacts.pos_lt hlt
    obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := r) (by omega))
    obtain ⟨n, hn, hnv⟩ := chunk_spec at' i
    obtain ⟨wi, hwi, hwv⟩ := ok_of_spec (Usize.div_spec at' (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
    obtain ⟨bit, hbit, hbv⟩ := ok_of_spec (Usize.rem_spec at' (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hwv hbv
    have hwl : wi.val < W.val := by rw [hwv]; exact word_lt hatl hw
    have hnw : at'.val % 64 + n.val ≤ 64 := by have : at'.val % 64 < 64 := Nat.mod_lt _ (by omega); omega
    have hn0 : 0 < n.val := by have : at'.val % 64 < 64 := Nat.mod_lt _ (by omega); omega
    have hnN : n.val ≤ N.val - r.val := by omega
    have hatn : at'.val + n.val ≤ N.val := by omega
    obtain ⟨x4, hx4, _, hx4b⟩ := ok_of_spec (U64.ShiftRight_spec (b.held.val.getD wi.val 0#u64) bit (by omega))
    /- Slots after the frontier, from `at'` on, before the end of the ring. -/
    have hposj : ∀ j, at'.val + j < N.val → pos N.val b.head.val (r.val + j) = at'.val + j := by
      intro j hj
      rw [ReceiveBufferFacts.pos_add (by rw [← hatv]; exact hj)]; rw [← hatv]
    /- Whole held words from `at'` on, when its word is held from `at'` to its end. -/
    obtain ⟨whole, hwhole, hwle, hwcell⟩ : ∃ whole : Usize,
        (if x4 = core.num.U64.MAX then
          (if n = byte_stream.WORD_BITS then
            byte_stream.ReceiveBuffer.full_run { b with readable_len := r } at' i
          else ok 0#usize)
        else ok 0#usize) = ok whole ∧
        whole.val ≤ N.val - r.val ∧ ∀ j, j < whole.val → ∃ x, cell b (r.val + j) = some x := by
      split
      · split
        · rename_i hn64
          have hn64' : n.val = 64 := by rw [hn64, word_bits_val]
          have hal : at'.val % 64 = 0 := by omega
          obtain ⟨c, hc, hcl, hcN, hcf⟩ := full_run_spec { b with readable_len := r } hw at' i hatl hal
          refine ⟨c, hc, by omega, fun j hj => ?_⟩
          have hheld : heldAt b.held (at'.val + j) = true := hcf _ (by omega) (by omega)
          unfold cell
          rw [hposj j (by omega), ite_eq_left hheld]
          exact ⟨_, rfl⟩
        · exact ⟨0#usize, rfl, by simp, fun j hj => by simp at hj⟩
      · exact ⟨0#usize, rfl, by simp, fun j hj => by simp at hj⟩
    by_cases hwp : 0 < whole.val
    · obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := whole) (by scalar_tac))
      have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
          ok (ControlFlow.cont { b with readable_len := r1 }) := by
        simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
          index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, bind_ok,
          show whole > 0#usize from lt_of_val_lt (by rw [zero_val]; exact hwp), hr1]
      simp only [hbody, bind_ok]
      obtain ⟨e, he, hev⟩ := ih (N.val - r1.val) (by omega) r1 rfl (by omega) (fun j hj => by
        by_cases hjr : j < r.val
        · exact hsome j hjr
        · have := hwcell (j - r.val) (by omega)
          rwa [show r.val + (j - r.val) = j by omega] at this)
      unfold byte_stream.ReceiveBuffer.advance_loop at he
      exact ⟨e, he, hev⟩
    · have hw0 : ¬ whole > 0#usize := fun h => hwp (by
        have := (UScalar.lt_equiv _ _).mp h; rw [zero_val] at this; exact this)
      obtain ⟨ones, hones, hle', hset, hclear⟩ := low_ones_spec x4 n (by omega)
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := ones) (by scalar_tac))
      /- The run's slots are the chunk's. -/
      have hcell : ∀ j, j < n.val → cell b (r.val + j) =
          if (UScalar.bv x4).getLsbD j then
            some (conv (b.bytes.val.getD (at'.val + j) 0#u8)) else none := by
        intro j hj
        have hp : pos N.val b.head.val (r.val + j) = at'.val + j := by
          rw [ReceiveBufferFacts.pos_add (by rw [← hatv]; omega)]; rw [← hatv]
        unfold cell
        rw [hp, hx4b, BitVec.getLsbD_ushiftRight, heldAt_chunk b.held hnw j hj, hwv, hbv]
      have hsome' : ∀ j, j < r1.val → ∃ x, cell b j = some x := by
        intro j hj
        by_cases hjr : j < r.val
        · exact hsome j hjr
        · have := hcell (j - r.val) (by omega)
          rw [show r.val + (j - r.val) = j by omega, ite_eq_left (hset _ (by omega))] at this
          exact ⟨_, this⟩
      by_cases hon : ones.val < n.val
      · have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
            ok (ControlFlow.done (b.bytes, b.held, b.head, b.base, b.right_edge, r1)) := by
          simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
            index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, hw0, hones, hr1, bind_ok, lt_of_val_lt hon]
        simp only [hbody, bind_ok]
        refine ⟨r1, rfl, ?_⟩
        symm
        apply ReceiveBufferFacts.leadingRun_length_eq
        · rw [hlen]; omega
        · intro j hj
          obtain ⟨x, hx⟩ := hsome' j hj
          exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
        · intro _
          have := hcell ones.val hon
          rw [ite_eq_right (by simp [hclear hon])] at this
          rw [view_slot, ite_eq_left (by omega), hr1v, this]
      · have hon' : ones.val = n.val := by omega
        have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
            ok (ControlFlow.cont { b with readable_len := r1 }) := by
          simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
            index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, hw0, hones, hr1, bind_ok,
            show ¬ ones < n from not_lt_of_val_le (by omega)]
        simp only [hbody, bind_ok]
        obtain ⟨e, he, hev⟩ := ih (N.val - r1.val) (by omega) r1 rfl (by omega) hsome'
        unfold byte_stream.ReceiveBuffer.advance_loop at he
        exact ⟨e, he, hev⟩
  · have hrN : r.val = N.val := by omega
    simp only [byte_stream.ReceiveBuffer.advance_loop.body, not_lt_of_val_le (show N.val ≤ r.val by omega), ↓reduceIte,
      bind_ok]
    refine ⟨r, rfl, ?_⟩
    symm
    apply ReceiveBufferFacts.leadingRun_length_eq
    · rw [hlen]; omega
    · intro j hj
      obtain ⟨x, hx⟩ := hsome j hj
      exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
    · intro h; rw [hlen] at h; omega

theorem advance_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (hh : b.head.val ≤ N.val)
    (hr : b.readable_len.val ≤ N.val) (hsome : ∀ j, j < b.readable_len.val → ∃ x, cell b j = some x) :
    ∃ e : Usize, byte_stream.ReceiveBuffer.advance b = ok { b with readable_len := e } ∧
      e.val = (view b).readableLength := by
  obtain ⟨e, he, hev⟩ := advance_loop_spec b hw hh _ b.readable_len rfl hr hsome
  refine ⟨e, ?_, hev⟩
  unfold byte_stream.ReceiveBuffer.advance
  have hb : ({ b with readable_len := b.readable_len } : byte_stream.ReceiveBuffer N W) = b := rfl
  rw [hb] at he
  simp only [he, bind_ok]
  rfl

/-! ## Freeing slots -/

theorem release_run_spec (s : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hb : start.val + len.val ≤ N.val) :
    ∃ h', byte_stream.ReceiveBuffer.release_run s start len = ok { s with held := h' } ∧
      ∀ p, heldAt h' p = (heldAt s.held p && !decide (start.val ≤ p ∧ p < start.val + len.val)) := by
  unfold byte_stream.ReceiveBuffer.release_run
  split
  · rename_i hpos
    have hl : 0 < len.val := by have := (UScalar.lt_equiv _ _).mp hpos; rw [zero_val] at this; exact this
    obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
    have hfl : first.val ≤ last.val := by omega
    have hlW : last.val < W.val := by omega
    have hfW : first.val < W.val := by omega
    have hlo64 : lo.val < 64 := by omega
    simp only [he, hf, hi, hla, hlo, bind_ok]
    split
    · rename_i heq
      have hsame : first.val = last.val := by rw [heq]
      obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64
        (by omega)
      refine ⟨s.held.set first (s.held.val.getD first.val 0#u64 &&& ~~~m),
        by simp only [hm, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW],
        fun p => ?_⟩
      exact heldAt_andnot s.held first hfW (a := start.val) (n := len.val) hsF
        (by omega) m (by intro i; rw [hmb, hsO]) p
    · rename_i hne
      have hlt : first.val < last.val := by
        have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
        (by rw [word_bits_val]; omega))
      rw [word_bits_val] at hr1v
      obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hf1v
      obtain ⟨h1, hh1⟩ : ∃ h1, h1 = s.held.set first (s.held.val.getD first.val 0#u64 &&& ~~~m1) := ⟨_, rfl⟩
      obtain ⟨⟨sl, back⟩, hsl, hslv, hsll, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
        h1 { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
        ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
      simp only at hslv hsll hback
      obtain ⟨sl2, hsl2, hsl2l, hsl2v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64 sl
        0#u64 (by simp))
      obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
        (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
            omega))
      rw [word_bits_val] at htv
      obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
        (by omega))
      obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
        (by simp only [zero_val]; omega)
      refine ⟨(back sl2).set last ((back sl2).val.getD last.val 0#u64 &&& ~~~m3), ?_, fun p => ?_⟩
      · simp only [hr1, hm1, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW, ← hh1, hf1,
          hsl, uncurry_apply_pair, hsl2, ht, hu, hm3, index_ok (back sl2) last hlW 0#u64,
          update_ok (back sl2) last hlW]
      · have hl1 : sl.length = last.val - f1.val := hsll
        rw [heldAt_andnot (back sl2) last hlW (a := t.val) (n := u.val) (by rw [htv]; omega)
          (by omega) m3
          (by intro i; rw [hm3b, zero_val, show t.val % 64 = 0 by rw [htv]; omega]) p]
        rw [heldAt_fill h1 (back sl2) f1.val sl.length 0#u64 (by omega) (by rw [hback, hsl2v]) p]
        rw [hh1, heldAt_andnot s.held first hfW (a := start.val) (n := r1.val) hsF
          (by omega) m1 (by intro i; rw [hm1b, hsO]) p]
        by_cases hmid : f1.val ≤ p / 64 ∧ p / 64 < f1.val + sl.length
        · rw [ite_eq_left hmid, zero_bits]
          have hin : start.val ≤ p ∧ p < start.val + len.val := by
            omega
          simp [hin]
        · rw [ite_eq_right hmid, Bool.and_assoc]
          congr 1
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [hl1] at hmid
          constructor
          · intro h; omega
          · intro h; omega
  · rename_i h0
    have hl : len.val = 0 := by
      have : ¬ (0#usize).val < len.val := fun h => h0 (lt_of_val_lt h)
      rw [zero_val] at this; omega
    refine ⟨s.held, rfl, fun p => ?_⟩
    simp [show ¬ (start.val ≤ p ∧ p < start.val + len.val) by omega]
/-! ## Inserting a segment -/

/-- The code's segment argument, the offset and the bytes, as the spec's. -/
def segment (offset : U64) (data : Slice U8) : ByteStream.OffsetData UInt8 := ⟨offset.val, data.val.map conv⟩

/-- The code's choices as the spec's. -/
def choice (c : byte_stream.Choice) : ByteStream.ReceiveBuffer.Choice :=
  ⟨match c.conflict with
    | .KeepFirst => .keepFirst
    | .Refuse => .refuse,
   match c.overflow with
    | .Trim => .trim
    | .Refuse => .refuse⟩

/-- The code's refusal as the spec's. -/
def refusal : byte_stream.Refusal → ByteStream.ReceiveBuffer.Refusal
  | .Overflow => .overflow
  | .Conflict => .conflict

/-- The refusal the code returned, if any. -/
def outcome : core.result.Result Unit byte_stream.Refusal → Option byte_stream.Refusal
  | .Ok _ => none
  | .Err e => some e

theorem rb_ext {x y : ByteStream.ReceiveBuffer UInt8} (hb : x.base = y.base) (hs : x.slots = y.slots) : x = y := by
  cases x; cases y; simp_all

theorem segment_length (offset : U64) (data : Slice U8) : (segment offset data).data.length = data.length := by
  simp [segment]

/-- Slot `j` after the store is the spec's: held bytes stay, empty slots take
the segment's byte. -/
theorem stored_eq (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val (span b) offset.val data.length) (j : Nat) (hj : j < span b) :
    stored b data.val s.val f.val k.val j =
      match cell b j with
      | some x => some x
      | none => (segment offset data).get (b.base.val + j) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val (span b) offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val (span b) j hj
  rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
  simp only at hg
  unfold stored
  rw [hg]
  by_cases hin : f.val ≤ j ∧ j < f.val + k.val
  · rw [ite_eq_left hin, ite_eq_left hin]
    have hlt : s.val + (j - f.val) < data.length := by omega
    have hd : (segment offset data).data[s.val + (j - f.val)]? = some (conv (data.val.getD (s.val + (j - f.val)) 0#u8)) := by
      simp only [segment, List.getElem?_map, getD_eq _ _ _ hlt, List.getElem?_eq_getElem hlt, Option.map_some]
    rw [hd]
  · rw [ite_eq_right hin, ite_eq_right hin]
    cases cell b j <;> rfl

/-- Storing and moving the frontier is the spec's `store`. -/
theorem commit_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val (span b) offset.val data.length) :
    ∃ b1 b2, byte_stream.ReceiveBuffer.store b data s f k = ok b1 ∧ byte_stream.ReceiveBuffer.advance b1 = ok b2 ∧
      Valid b2 ∧ b2.base = b.base ∧ usable b2 = (usable b).store (segment offset data) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val (span b) offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  have hn := span_le b
  obtain ⟨b1, hst, hhead, hbase, hedge, hready, hcells⟩ := store_spec b hv data s f k
    (le_trans hbd.1 hn) hbd.2
  have hspan : span b1 = span b := by rw [span, hbase, span]
  have hview1 : usable b1 = (usable b).store (segment offset data) := by
    apply rb_ext (by simp only [usable_base, hbase]; rfl)
    apply List.ext_getElem?
    intro j
    rw [usable_slot, ByteStream.ReceiveBuffer.slots_store, usable_slot, hspan]
    by_cases hj : j < span b
    · rw [ite_eq_left hj, ite_eq_left hj, Option.map_some, hcells j (by omega), stored_eq b offset data s f k ho j hj]
      cases cell b j <;> rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      rfl
  have hsome : ∀ j, j < b1.readable_len.val → ∃ x, cell b1 j = some x := by
    intro j hj
    rw [hready] at hj
    have hjN : j < N.val := by have := ready_le b hv; omega
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j hj
    refine ⟨x, ?_⟩
    rw [hcells j hjN]
    unfold stored
    split
    · rw [hx]
    · exact hx
  obtain ⟨e, had, hev⟩ := advance_spec b1 hv.words (by rw [hhead]; exact head_le b hv)
    (by rw [hready]; exact ready_le b hv) hsome
  refine ⟨b1, _, hst, had,
    { words := hv.words, head := ?_, edge := ?_, unused := ?_, ready := ?_ }, hbase, hview1⟩
  · show HeadOk N.val b1.head.val
    rw [hhead]; exact hv.head
  · show b1.right_edge.val = b1.base.val + span b1
    rw [hedge, hbase, hspan]; exact hv.edge
  · intro j hj hj'
    change span b1 ≤ j at hj'
    rw [hspan] at hj'
    show cell b1 j = none
    rw [hcells j hj, stored, ite_eq_right (by omega)]
    exact hv.unused j hj hj'
  · show e.val = (view { b1 with readable_len := e }).readableLength
    rw [view_ready]; exact hev

open Classical in
/-- The code's conflict question is the spec's `Conflicts`. -/
theorem conflicts_iff_differs (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val (span b) offset.val data.length) :
    (usable b).Conflicts (segment offset data) ↔ ∃ i, i < k.val ∧ Differs b data.val s.val f.val i := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val (span b) offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  rw [ReceiveBufferFacts.conflicts_iff_slots, usable_base]
  constructor
  · rintro ⟨j, x, y, hjs, hjg, hne⟩
    rw [usable_slot] at hjs
    split at hjs
    · rename_i hj
      simp only [Option.some.injEq] at hjs
      have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val (span b) j hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg] at hjg
      split at hjg
      · rename_i hin
        have hlt : s.val + (j - f.val) < data.length := by omega
        simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
          Option.some.injEq] at hjg
        refine ⟨j - f.val, by omega, x, by rw [show f.val + (j - f.val) = j by omega, hjs], ?_⟩
        rw [getD_eq _ _ _ hlt, hjg]
        exact hne
      · cases hjg
    · cases hjs
  · rintro ⟨i, hi, x, hx, hne⟩
    have hj : f.val + i < span b := by omega
    have hlt : s.val + i < data.length := by omega
    refine ⟨f.val + i, x, conv (data.val.getD (s.val + i) 0#u8), ?_, ?_, hne⟩
    · rw [usable_slot, ite_eq_left hj, hx]
    · have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val (span b) (f.val + i) hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg, ite_eq_left (by omega), show f.val + i - f.val = i by omega]
      simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, getD_eq _ _ _ hlt]

theorem overflows_iff_view (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) :
    (usable b).Overflows (segment offset data) ↔
      data.length ≠ 0 ∧ b.base.val + span b < offset.val + data.length := by
  rw [ReceiveBufferFacts.overflows_iff_length, segment_length, usable_capacity, usable_base]
  rfl

/-- The reader stays in place. A refusal leaves the entire ring unchanged,
and a successful insertion agrees with the spec on every usable slot. -/
structure InsertResult (b b' : byte_stream.ReceiveBuffer N W) (r : core.result.Result Unit byte_stream.Refusal)
    (expected : Except ByteStream.ReceiveBuffer.Refusal (ByteStream.ReceiveBuffer UInt8)) : Prop where
  valid : Valid b'
  base : b'.base = b.base
  agrees : match expected with
    | .ok v => outcome r = none ∧ usable b' = v
    | .error e => (outcome r).map refusal = some e ∧ b' = b

theorem insert_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (c : byte_stream.Choice) (offset : U64)
    (data : Slice U8) :
    ∃ r b', byte_stream.ReceiveBuffer.insert b c offset data = ok (r, b') ∧
      InsertResult b b' r ((usable b).insert (choice c) (segment offset data)) := by
  have hlenv : (UScalar.cast .U64 (Slice.len data)).val = data.length := by rw [wide, Slice.len_val]
  obtain ⟨s, f, k, ho, hov⟩ := overlap_spec b hv offset (UScalar.cast .U64 (Slice.len data))
    (by rw [hlenv]; exact data.property)
  rw [hlenv] at hov
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val (span b) offset.val data.length
  rw [← hov] at hbd
  simp only at hbd
  obtain ⟨b1, b2, hst, had, hv2, hbase, hview2⟩ := commit_spec b hv offset data s f k hov
  have hconf := conflicts_spec b hv data s f k (le_trans hbd.1 (span_le b)) hbd.2
  have hover := overflows_spec b hv offset (UScalar.cast .U64 (Slice.len data))
  rw [hlenv] at hover
  have hciff := conflicts_iff_differs b offset data s f k hov
  have hoiff := overflows_iff_view b offset data
  unfold byte_stream.ReceiveBuffer.insert ByteStream.ReceiveBuffer.insert
  simp only [lift, bind_ok]
  obtain ⟨cc, co⟩ := c
  cases co <;> cases cc
  · -- trim, keepFirst
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hst, had, bind_ok]
    refine ⟨_, _, rfl, { valid := hv2, base := hbase, agrees := ?_ }⟩
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    exact ⟨rfl, hview2⟩
  · -- trim, refuse
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hconf, bind_ok]
    by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
    · simp only [hC, decide_true, ↓reduceIte]
      refine ⟨_, _, rfl, { valid := hv, base := rfl, agrees := ?_ }⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, hciff.mpr hC]
      simp [outcome, refusal]
    · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
      refine ⟨_, _, rfl, { valid := hv2, base := hbase, agrees := ?_ }⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, show ¬ (usable b).Conflicts (segment offset data)
        from fun h => hC (hciff.mp h)]
      exact ⟨rfl, hview2⟩
  · -- refuse, keepFirst
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + span b < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, { valid := hv, base := rfl, agrees := ?_ }⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hst, had, bind_ok]
      refine ⟨_, _, rfl, { valid := hv2, base := hbase, agrees := ?_ }⟩
      simp only [true_and, show ¬ (usable b).Overflows (segment offset data) from fun h => hO (hoiff.mp h),
        ↓reduceIte, reduceCtorEq, false_and]
      exact ⟨rfl, hview2⟩
  · -- refuse, refuse
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + span b < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, { valid := hv, base := rfl, agrees := ?_ }⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hconf, bind_ok]
      have hnO : ¬ (usable b).Overflows (segment offset data) := fun h => hO (hoiff.mp h)
      by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
      · simp only [hC, decide_true, ↓reduceIte]
        refine ⟨_, _, rfl, { valid := hv, base := rfl, agrees := ?_ }⟩
        simp only [true_and, hnO, hciff.mpr hC, ↓reduceIte]
        simp [outcome, refusal]
      · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
        refine ⟨_, _, rfl, { valid := hv2, base := hbase, agrees := ?_ }⟩
        simp only [true_and, hnO, show ¬ (usable b).Conflicts (segment offset data) from fun h => hC (hciff.mp h),
          ↓reduceIte]
        exact ⟨rfl, hview2⟩


end ReceiveBufferProofs
