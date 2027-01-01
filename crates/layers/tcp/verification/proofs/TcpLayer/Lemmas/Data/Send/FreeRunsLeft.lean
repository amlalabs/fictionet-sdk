import TcpLayer.Lemmas.Data.Send.SendRoomWrite

/-! # The free room of a send buffer, with any octets written in it

`Ring::free_runs_mut` hands out the free room in one or two runs. Whatever the caller leaves in them,
the ring holds the octets it held. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopFrameSendHeld TcpLayerTopDataSendRoom

set_option autoImplicit false

namespace TcpLayerTopDataSendRoom

/-- The room is handed out whole, in runs whose first is not empty; none is handed out when the
buffer is full. -/
theorem free_runs_size {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) {r : ring.Ring B}
    (wf : RingWf lw r) {runs : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → ring.Ring B}
    (run : ring.Ring.free_runs_mut bR bM r = ok (runs, back)) :
    match runs with
    | none => r.size.val - r.len.val = 0
    | some (first, second) => 0 < first.length ∧
        first.length + second.length = r.size.val - r.len.val := by
  have sub {x y z : Usize} (h : x - y = ok z) : z.val = x.val - y.val := by
    have fact := UScalar.sub_equiv x y
    rw [h] at fact
    obtain ⟨_, whole, _⟩ := fact
    omega
  have cutAt {x a b : Slice U8} {n : Usize} {join : Slice U8 × Slice U8 → Slice U8} (le : n.val ≤ x.length)
      (h : core.slice.Slice.split_at_mut x n = ok ((a, b), join)) :
      a.length = n.val ∧ b.length = x.length - n.val := by
    obtain ⟨_, _, _, same, _, _, la, lb, _⟩ := split_at_mut_ok x n le
    obtain ⟨sides, _⟩ := Library.ok_pair_inj (h.symm.trans same)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj sides
    exact ⟨la, lb⟩
  have placed {s whole : Slice U8} {last at_ : Usize} {put : Slice U8 → B} (view : bR.as_ref r.storage = ok s)
      (borrow : bM.as_mut r.storage = ok (whole, put)) (held : r.start + r.len = ok last)
      (wrap : ring.wrap last (Slice.len s) = ok at_) (some_ : 0 < r.size.val) :
      s = lw.view r.storage ∧ whole = s ∧ at_.val < s.length := by
    obtain rfl := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    obtain ⟨_, seen, _⟩ := lw.as_mut r.storage
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (borrow.symm.trans seen)
    have sum : last.val = r.start.val + r.len.val := by
      have fact := UScalar.add_equiv r.start r.len
      rw [held] at fact
      exact fact.2.1
    obtain ⟨_, len, start, _⟩ := wf.sized
    have start := start some_
    obtain ⟨_, same, _, lt⟩ := TcpEffect.wrap_mod last r.size some_ (by omega)
    rw [← wf.size_eq] at wrap
    obtain rfl := Library.ok_inj (wrap.symm.trans same)
    exact ⟨rfl, rfl, by rwa [wf.stored]⟩
  have positive {x : Usize} (h : ¬ x = 0#usize) : 0 < x.val := by
    by_contra zero
    exact h (UScalar.eq_of_val_eq (by simpa using zero))
  cases (TcpEffect.free_runs_mut_effect bR bM r _).mp run with
  | full view free zero _ =>
    obtain rfl := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    have := sub free
    rw [zero, Slice.len_val, wf.stored] at this
    exact this.symm
  | within view free nonzero held wrap borrow cut after fits lendFirst lendSecond _ =>
    have room := sub free
    have some_ := positive nonzero
    have view' := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    obtain ⟨rfl, rfl, inside⟩ := placed view borrow held wrap (by rw [← wf.stored, view', ← Slice.len_val]; omega)
    have toEnd := sub after
    rw [Slice.len_val, wf.stored] at room toEnd
    have fits : _ ≤ _ := UScalar.le_equiv _ _ |>.mp fits
    have stored := wf.stored
    obtain ⟨headLen, tailLen⟩ := cutAt (by omega) cut
    obtain ⟨firstLen, _⟩ := cutAt (by omega) lendFirst
    obtain ⟨secondLen, _⟩ := cutAt (by simp) lendSecond
    have none_ : (0#usize).val = 0 := rfl
    exact ⟨by omega, by omega⟩
  | around view free nonzero held wrap borrow cut after passes wrapped lendSecond _ =>
    have room := sub free
    have some_ := positive nonzero
    have view' := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    obtain ⟨rfl, rfl, inside⟩ := placed view borrow held wrap (by rw [← wf.stored, view', ← Slice.len_val]; omega)
    have toEnd := sub after
    have over := sub wrapped
    rw [Slice.len_val, wf.stored] at room toEnd
    have passes : ¬ _ ≤ _ := fun le => passes (UScalar.le_equiv _ _ |>.mpr le)
    obtain ⟨_, len, start, _⟩ := wf.sized
    have stored := wf.stored
    obtain ⟨headLen, tailLen⟩ := cutAt (by omega) cut
    obtain ⟨secondLen, _⟩ := cutAt (by omega) lendSecond
    exact ⟨by omega, by omega⟩

/-- What a caller leaves of the runs handed out: runs of the same lengths. -/
def SameRuns : Option (Slice U8 × Slice U8) → Option (Slice U8 × Slice U8) → Prop
  | none, none => True
  | some (first, second), some (first', second') => first'.length = first.length ∧ second'.length = second.length
  | _, _ => False

/-- The ring after any octets are left in the runs handed out. -/
theorem free_runs_left {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (wf : RingWf lw r) :
    ∃ runs back, ring.Ring.free_runs_mut bR bM r = ok (runs, back) ∧ ∀ left, SameRuns runs left →
      ∃ r', back left = r' ∧ r' = { r with storage := r'.storage } ∧
        (lw.view r'.storage).length = (lw.view r.storage).length ∧
        ∀ k, k < r.len.val → ringByteAt lw r' k = ringByteAt lw r k := by
  obtain ⟨runs, back, run, -⟩ := free_runs_write_ring lw r (Slice.from [] (by simp)) wf
  have size := free_runs_size lw wf run
  refine ⟨runs, back, run, fun left same => ?_⟩
  rcases runs with _ | ⟨a, b⟩ <;> rcases left with _ | ⟨a', b'⟩ <;> try exact same.elim
  · obtain ⟨_, _, again, r', written, kept, len, -, bytes, _⟩ :=
      free_runs_write_ring lw r (Slice.from [] (by simp)) wf
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans run)
    exact ⟨r', written, kept, len, bytes⟩
  · obtain ⟨la, lb⟩ := same
    dsimp only at size
    have fits : (a'.val ++ b'.val).length ≤ Usize.max := by
      have cap := wf.sized.1
      have : (a'.val ++ b'.val).length = a'.length + b'.length := List.length_append
      omega
    obtain ⟨_, _, again, r', written, kept, len, -, bytes, _⟩ :=
      free_runs_write_ring lw r (Slice.from (a'.val ++ b'.val) fits) wf
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans again)
    refine ⟨r', ?_, kept, len, bytes⟩
    rw [← written]
    have la' : a'.val.length = a.val.length := la
    have lb' : b'.val.length = b.val.length := lb
    show back (some (a', b')) = back (some _)
    have whole : (Slice.from (a'.val ++ b'.val) fits).val = a'.val ++ b'.val := Slice.from_val _ _
    have back_ : (a'.val ++ b'.val).drop a.length = b'.val := by rw [← la, Slice.length, List.drop_left]
    rw [whole, back_]
    congr 3
    · apply Slice.ext
      rw [writtenOver_val, ← la', List.take_left, List.drop_eq_nil_of_le (by simp [la']), List.append_nil]
    · apply Slice.ext
      rw [writtenOver_val, ← lb', List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]

end TcpLayerTopDataSendRoom
