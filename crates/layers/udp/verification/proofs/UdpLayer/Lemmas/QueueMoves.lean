import CoreProofs.Lemmas.CountedLength
import UdpLayer.Lemmas.QueueEntries
import UdpLayer.Lemmas.RingMoved

/-! # Moving octets in a queue's ring

`Queue::move_up` moves a run of octets further on in the ring (`move_up_spec`)
and `Queue::move_down` moves one back (`move_down_spec`); nothing else of the
queue changes. This is the only file that opens them. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

universe u v

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- `move_up` from where the octets from `«end»` on have moved: the rest, down
to `head`, moves too. -/
private theorem move_up_loop_spec (hP : Lawful refP mutP) (gap head : Usize) (tail : Nat) (was : List U8)
    (some_ : 0 < gap.val) (room : tail + gap.val ≤ was.length) :
    ∀ (k : Nat) («end» : Usize) (q : Queue M P) (now : Slice U8), «end».val - head.val = k →
      head.val ≤ «end».val → «end».val ≤ tail → refP.as_ref q.payload = ok now →
      UdpRing.MovedFrom gap.val tail «end».val was now.val →
      ∃ t' now', Queue.move_up_loop mutP q head gap «end» = ok { q with payload := t' } ∧ refP.as_ref t' = ok now' ∧
        UdpRing.MovedFrom gap.val tail head.val was now'.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro last q now hk lo hi read part
  rw [Queue.move_up_loop]
  by_cases more : last > head
  · have more' : head.val < last.val := more
    have size : now.length = was.length := part.length
    obtain ⟨left, hleft, leftVal⟩ := ok_of_spec (Usize.sub_spec (x := last) (y := head) (by omega))
    obtain ⟨n, hn, nPos, nGap, nLeft⟩ : ∃ n : Usize, (if left < gap then ok left else ok gap) = ok n ∧
        0 < n.val ∧ n.val ≤ gap.val ∧ n.val ≤ last.val - head.val := by
      by_cases small : left < gap
      · have : left.val < gap.val := small
        exact ⟨left, by rw [ite_eq_left small], by omega, by omega, by omega⟩
      · have : ¬ left.val < gap.val := small
        exact ⟨gap, by rw [ite_eq_right small], by omega, by omega, by omega⟩
    obtain ⟨back, hmut, keep⟩ := lawful_of hP read
    obtain ⟨⟨⟨front, rest⟩, join⟩, hsplit, cut⟩ := ok_of_spec (core.slice.Slice.split_at_mut.spec now last (by omega))
    simp only [WP.uncurry'_pair] at cut
    obtain ⟨frontLen, restLen, frontVal, restVal, joined⟩ := cut
    obtain ⟨i, hi', iVal⟩ := ok_of_spec (Usize.sub_spec (x := gap) (y := n) (by omega))
    obtain ⟨window, put_, hwindow, shape⟩ := range_mut_spec
      ({ start := i, «end» := gap } : core.ops.range.Range Usize) rest
      (by show i.val ≤ gap.val; omega) (by show gap.val ≤ rest.length; omega)
    obtain ⟨i1, hi1, i1Val⟩ := ok_of_spec (Usize.sub_spec (x := last) (y := n) (by omega))
    obtain ⟨piece, hpiece, pieceVal, pieceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := i1 } : core.ops.range.RangeFrom Usize) front (by show i1.val ≤ front.length; omega))
    have windowLen : window.length = gap.val - i.val := shape.length
    obtain ⟨copied, hcopied, isPiece⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 window piece (by rw [windowLen, pieceLen]; show _ = front.length - i1.val; omega))
    subst isPiece
    have restNow : (put_ copied).length = now.length - last.val := by
      show (put_ copied).val.length = _
      rw [shape.write, Slice.setSlice!_val, List.length_setSlice!]
      exact restLen
    obtain ⟨newVal, newLen⟩ := joined front (put_ copied) frontLen restNow
    have pieceIs : copied.val = (now.val.drop (last.val - n.val)).take n.val := by
      rw [pieceVal, frontVal, List.drop_take]
      show List.take (last.val - i1.val) (List.drop i1.val now.val) = _
      rw [i1Val.1]
      congr 1
      omega
    have value : (join (front, put_ copied)).val =
        now.val.take (last.val - n.val + gap.val) ++ (now.val.drop (last.val - n.val)).take n.val ++
          now.val.drop (last.val + gap.val) := by
      have copiedLen : copied.val.length = n.val := by
        have := pieceLen
        simp only [Slice.length] at this frontLen
        rw [this, frontLen]
        show last.val - i1.val = n.val
        omega
      rw [newVal, shape.write, Slice.setSlice!_val, setSlice_eq _ _ _ (by
          simp only [Slice.length] at restLen
          rw [copiedLen, restLen]
          simp only [Slice.length] at size
          show i.val + n.val ≤ _
          omega), copiedLen, frontVal, restVal, pieceIs, List.drop_drop]
      show now.val.take last.val ++ ((now.val.drop last.val).take i.val ++ _ ++ now.val.drop (last.val + (i.val + n.val))) = _
      rw [show last.val - n.val + gap.val = last.val + i.val by omega, List.take_add,
        show last.val + (i.val + n.val) = last.val + gap.val by omega]
      simp only [List.append_assoc]
    have part' : UdpRing.MovedFrom gap.val tail i1.val was (join (front, put_ copied)).val := by
      rw [value, i1Val.1]
      exact part.step (by omega) hi (by omega)
    obtain ⟨t', now', run, read', all⟩ := ih (i1.val - head.val) (by omega) i1
      { q with payload := back (join (front, put_ copied)) } _
      rfl (by omega) (by omega) (keep _ newLen) part'
    refine ⟨t', now', ?_, read', all⟩
    simp only [more, ↓reduceIte, hleft, Std.bind_ok, hn, hmut, uncurry_apply_pair, hsplit, hi',
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hwindow, hi1, core.slice.index.Slice.index, hpiece, hcopied]
    exact run
  · have done : last.val = head.val := by
      have : ¬ head.val < last.val := more
      omega
    refine ⟨q.payload, now, by simp only [more, ↓reduceIte], read, by rw [← done]; exact part⟩

/-- `move_up` moves the octets from `head` to `tail` `gap` further on. -/
theorem move_up_spec (hP : Lawful refP mutP) {q : Queue M P} {head tail gap : Usize} {was : Slice U8}
    (some_ : 0 < gap.val) (order : head.val ≤ tail.val) (read : refP.as_ref q.payload = ok was)
    (room : tail.val + gap.val ≤ was.length) :
    ∃ t' now, Queue.move_up refM mutM refP mutP q head tail gap = ok { q with payload := t' } ∧
      refP.as_ref t' = ok now ∧ UdpRing.MovedFrom gap.val tail.val head.val was.val now.val :=
  move_up_loop_spec refP mutP hP gap head tail.val was.val some_ room _ tail q was rfl order (le_refl _) read
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => by omega, fun _ _ => rfl⟩

/-- `move_down` from where the octets before `«from»` have moved: the rest, up
to `tail`, moves too. -/
private theorem move_down_loop_spec (hP : Lawful refP mutP) (gap tail : Usize) (head : Nat) (was : List U8)
    (some_ : 0 < gap.val) (low : gap.val ≤ head) (room : tail.val ≤ was.length) :
    ∀ (k : Nat) («from» : Usize) (q : Queue M P) (now : Slice U8), tail.val - «from».val = k →
      head ≤ «from».val → «from».val ≤ tail.val → refP.as_ref q.payload = ok now →
      UdpRing.MovedBack gap.val head «from».val was now.val →
      ∃ t' now', Queue.move_down_loop mutP q tail gap «from» = ok { q with payload := t' } ∧
        refP.as_ref t' = ok now' ∧ UdpRing.MovedBack gap.val head tail.val was now'.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro first q now hk lo hi read part
  rw [Queue.move_down_loop]
  by_cases more : first < tail
  · have more' : first.val < tail.val := more
    have size : now.length = was.length := part.length
    obtain ⟨left, hleft, leftVal⟩ := ok_of_spec (Usize.sub_spec (x := tail) (y := first) (by omega))
    obtain ⟨n, hn, nPos, nGap, nLeft⟩ : ∃ n : Usize, (if left < gap then ok left else ok gap) = ok n ∧
        0 < n.val ∧ n.val ≤ gap.val ∧ n.val ≤ tail.val - first.val := by
      by_cases small : left < gap
      · have : left.val < gap.val := small
        exact ⟨left, by rw [ite_eq_left small], by omega, by omega, by omega⟩
      · have : ¬ left.val < gap.val := small
        exact ⟨gap, by rw [ite_eq_right small], by omega, by omega, by omega⟩
    obtain ⟨back, hmut, keep⟩ := lawful_of hP read
    obtain ⟨⟨⟨front, rest⟩, join⟩, hsplit, cut⟩ := ok_of_spec (core.slice.Slice.split_at_mut.spec now first (by omega))
    simp only [WP.uncurry'_pair] at cut
    obtain ⟨frontLen, restLen, frontVal, restVal, joined⟩ := cut
    obtain ⟨i, hi', iVal⟩ := ok_of_spec (Usize.sub_spec (x := first) (y := gap) (by omega))
    obtain ⟨i1, hi1, i1Val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := n) (by scalar_tac))
    obtain ⟨window, put_, hwindow, shape⟩ := range_mut_spec
      ({ start := i, «end» := i1 } : core.ops.range.Range Usize) front
      (by show i.val ≤ i1.val; omega) (by show i1.val ≤ front.length; omega)
    obtain ⟨piece, hpiece, pieceVal, pieceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := n } : core.ops.range.RangeTo Usize) rest (by show n.val ≤ rest.length; omega))
    have windowLen : window.length = i1.val - i.val := shape.length
    have pieceN : piece.length = n.val := pieceLen
    obtain ⟨copied, hcopied, isPiece⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 window piece (by rw [windowLen, pieceN]; omega))
    subst isPiece
    have frontNow : (put_ copied).length = first.val := by
      show (put_ copied).val.length = _
      rw [shape.write, Slice.setSlice!_val, List.length_setSlice!]
      exact frontLen
    obtain ⟨newVal, newLen⟩ := joined (put_ copied) rest frontNow restLen
    obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := first) (y := n) (by scalar_tac))
    have pieceIs : copied.val = (now.val.drop first.val).take n.val := by
      rw [pieceVal, restVal]
      rfl
    have value : (join (put_ copied, rest)).val =
        now.val.take (first.val - gap.val) ++ (now.val.drop first.val).take n.val ++
          now.val.drop (first.val - gap.val + n.val) := by
      have copiedLen : copied.val.length = n.val := pieceN
      have fits : i.val + copied.val.length ≤ front.val.length := by
        simp only [Slice.length] at frontLen
        omega
      rw [newVal, shape.write, Slice.setSlice!_val, setSlice_eq _ _ _ fits, copiedLen, frontVal, restVal, pieceIs,
        List.take_take, List.drop_take, iVal.1, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
        List.append_assoc]
      congr 2
      rw [show now.val.drop first.val =
          (now.val.drop (first.val - gap.val + n.val)).drop (first.val - (first.val - gap.val + n.val)) by
        rw [List.drop_drop]; congr 1; omega]
      exact List.take_append_drop _ _
    have part' : UdpRing.MovedBack gap.val head next.val was (join (put_ copied, rest)).val := by
      rw [value, nextVal]
      exact part.step low lo (by omega)
    obtain ⟨t', now', run, read', all⟩ := ih (tail.val - next.val) (by omega) next
      { q with payload := back (join (put_ copied, rest)) } _ rfl (by omega) (by omega) (keep _ newLen) part'
    refine ⟨t', now', ?_, read', all⟩
    simp only [more, ↓reduceIte, hleft, Std.bind_ok, hn, hmut, uncurry_apply_pair, hsplit, hi', hi1,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hwindow, core.slice.index.Slice.index, hpiece, hcopied, hnext]
    exact run
  · have done : first.val = tail.val := by
      have : ¬ first.val < tail.val := more
      omega
    refine ⟨q.payload, now, by simp only [more, ↓reduceIte], read, by rw [← done]; exact part⟩

/-- `move_down` moves the octets from `head` to `tail` `gap` back. -/
theorem move_down_spec (hP : Lawful refP mutP) {q : Queue M P} {head tail gap : Usize} {was : Slice U8}
    (some_ : 0 < gap.val) (low : gap.val ≤ head.val) (order : head.val ≤ tail.val)
    (read : refP.as_ref q.payload = ok was) (room : tail.val ≤ was.length) :
    ∃ t' now, Queue.move_down refM mutM refP mutP q head tail gap = ok { q with payload := t' } ∧
      refP.as_ref t' = ok now ∧ UdpRing.MovedBack gap.val head.val tail.val was.val now.val :=
  move_down_loop_spec refP mutP hP gap tail head.val was.val some_ low room _ head q was rfl (le_refl _) order read
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩

/-- `move_up` leaves as many datagrams queued. -/
theorem move_up_len {M : Type u} {P : Type v} (mutP : core.convert.AsMut P (Slice U8))
    {gap : Usize} (some_ : 0 < gap.val) (bound : Usize) :
    ∀ (k : Nat) (at_ : Usize) (q q' : Queue M P), at_.val = k →
      Queue.move_up_loop mutP q bound gap at_ = ok q' → q'.len = q.len := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro at_ q q' hk run
  rw [Queue.move_up_loop] at run
  split at run
  · rename_i more
    obtain ⟨left, hleft, run⟩ := Library.bind_ok_inv run
    obtain ⟨n, hn, run⟩ := Library.bind_ok_inv run
    have leftVal := Counted.uscalar_sub_ok hleft
    have positive : 0 < n.val := by
      split at hn <;> obtain rfl := Library.ok_inj hn <;> scalar_tac
    iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, hnext, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have nextVal := Counted.uscalar_sub_ok hnext
    exact (ih next.val (by omega) next _ _ rfl run :)
  · rw [Library.ok_inj run]

/-- `move_up` returns only for a run that ends inside the storage. -/
theorem move_up_end {M : Type u} {P : Type v} (mutP : core.convert.AsMut P (Slice U8)) {gap bound at_ : Usize} {q q' : Queue M P}
    (run : Queue.move_up_loop mutP q bound gap at_ = ok q') :
    at_.val ≤ bound.val ∨ ∃ pay back, mutP.as_mut q.payload = ok (pay, back) ∧ at_.val ≤ pay.length := by
  rw [Queue.move_up_loop] at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨pay, back⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, cut, _⟩ := Library.bind_ok_inv run
    refine .inr ⟨pay, back, read, ?_⟩
    by_contra past
    simp [core.slice.Slice.split_at_mut, past] at cut
  · next done => exact .inl (Nat.le_of_not_lt done)

/-- `move_down` leaves as many datagrams queued. -/
theorem move_down_len {M : Type u} {P : Type v} (mutP : core.convert.AsMut P (Slice U8))
    {gap : Usize} (some_ : 0 < gap.val) (bound : Usize) :
    ∀ (k : Nat) (at_ : Usize) (q q' : Queue M P), bound.val - at_.val = k →
      Queue.move_down_loop mutP q bound gap at_ = ok q' → q'.len = q.len := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro at_ q q' hk run
  rw [Queue.move_down_loop] at run
  split at run
  · rename_i more
    obtain ⟨left, hleft, run⟩ := Library.bind_ok_inv run
    obtain ⟨n, hn, run⟩ := Library.bind_ok_inv run
    have leftVal := Counted.uscalar_sub_ok hleft
    have positive : 0 < n.val := by
      split at hn <;> obtain rfl := Library.ok_inj hn <;> scalar_tac
    iterate 7 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, hnext, run⟩ := Library.bind_ok_inv run
    have nextVal := Counted.uscalar_add_ok hnext
    exact (ih (bound.val - next.val) (by scalar_tac) next _ _ rfl run :)
  · rw [Library.ok_inj run]

end UdpQueue
