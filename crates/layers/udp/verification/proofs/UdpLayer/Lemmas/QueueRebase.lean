import UdpLayer.Lemmas.QueueEntries

/-! # Naming where a queue's moved runs lie

`Queue::rebase` corrects the offsets of the entries from some place on whose
octets have moved as one run (`rebase_spec`). This is the only file that opens
it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The entry `m`, its run at `o`. -/
def placedAt (o : Nat) (m : Meta) : Meta := { m with offset := ⟨BitVec.ofNat _ o⟩ }

theorem placedAt_offset {o : Nat} {m : Meta} (fits : o ≤ Usize.max) : (placedAt o m).offset.val = o := by
  show (BitVec.ofNat UScalarTy.Usize.numBits o).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  omega

/-- The entry whose run is at `o` is the one with that offset. -/
theorem placedAt_eq {o : Usize} {n : Nat} {m : Meta} (is : o.val = n) : { m with offset := o } = placedAt n m := by
  have : o = (placedAt n m).offset :=
    UScalar.eq_of_val_eq (is.trans (placedAt_offset (by have := o.hmax; scalar_tac)).symm)
  rw [this]
  rfl

/-- The entry `m`, its run `gap` octets further on. -/
def moved (gap : Nat) (m : Meta) : Meta := placedAt (m.offset.val + gap) m

/-- The entry `m`, whose octets have moved with the run that lay from
`«from»` on and lies from `«to»` on. -/
def rebased («from» «to» : Nat) (m : Meta) : Meta := placedAt (m.offset.val + «to» - «from») m

theorem moved_offset {gap : Nat} {m : Meta} (fits : m.offset.val + gap ≤ Usize.max) :
    (moved gap m).offset.val = m.offset.val + gap := placedAt_offset fits

@[simp] theorem moved_zero (m : Meta) : moved 0 m = m := (placedAt_eq rfl).symm

@[simp] theorem map_moved_zero (es : List Meta) : es.map (moved 0) = es := by
  rw [show moved 0 = id from funext moved_zero, List.map_id]

/-- The entries `met'` that naming the runs of `es` anew, from the one with
`first` older ones on, leaves of `met`; the oldest entry is at `start`. -/
structure Renamed (start first «from» «to» : Nat) (es : List Meta) (met met' : Slice Meta) : Prop where
  /-- As many places. -/
  length : met'.length = met.length
  /-- The older ones as they were. -/
  before : ∀ j, j < first → met'.val[(start + j) % met.length]? = met.val[(start + j) % met.length]?
  /-- Each other one names where its run lies. -/
  after : ∀ j (hj : j < es.length), first ≤ j →
    met'.val[(start + j) % met.length]? = some (rebased «from» «to» es[j])

/-- `rebase`'s loop from the entry with `seen` older ones on. -/
private theorem rebase_loop_spec (hM : Lawful refM mutM) (start len «from» «to» entries : Usize) (es : List Meta)
    (count : es.length = len.val) (room : len.val ≤ entries.val) (at_ : start.val < entries.val)
    (twice : entries.val + entries.val ≤ Usize.max) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k → seen.val ≤ len.val →
      refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j → met.val[(start.val + j) % met.length]? = some es[j]) →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        «from».val ≤ es[j].offset.val + «to».val ∧ es[j].offset.val + «to».val ≤ Usize.max) →
      ∃ t' met', Queue.rebase_loop refM mutM t start len «from» «to» entries seen = ok t' ∧ refM.as_ref t' = ok met' ∧
        Renamed start.val seen.val «from».val «to».val es met met' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle read _ _ _
    refine ⟨t, met, ?_, read, rfl, fun _ _ => rfl, fun j hj hj' => by omega⟩
    rw [Queue.rebase_loop]
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle read size slots inside
    have more : seen < len := by scalar_tac
    have here : seen.val < es.length := by omega
    obtain ⟨at', hat, atVal⟩ := ok_of_spec (Usize.add_spec (x := start) (y := seen) (by scalar_tac))
    obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec at' entries (by omega)
    have slotIs : slot.val = (start.val + seen.val) % met.length := by rw [slotVal, atVal, size]
    have slotIn : slot.val < met.length := by rw [slotIs]; exact Nat.mod_lt _ (by omega)
    obtain ⟨m, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met slot slotIn)
    have isEntry : m = es[seen.val] := by
      have := slots seen.val here (le_refl _)
      rw [← slotIs, List.getElem?_eq_getElem slotIn, Option.some.injEq] at this
      exact mVal.trans this
    have fits := inside seen.val here (le_refl _)
    rw [← isEntry] at fits
    obtain ⟨past, hpast, pastVal⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := «to») fits.2)
    obtain ⟨offset, hoffset, offsetVal⟩ := ok_of_spec (Usize.sub_spec (x := past) (y := «from») (by omega))
    have named : { m with offset := offset } = rebased «from».val «to».val m := placedAt_eq (by omega)
    obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    have nextIs : next.val = seen.val + 1 := nextVal
    have other : ∀ j, j < es.length → j ≠ seen.val → (start.val + j) % met.length ≠ slot.val := by
      intro j hj hne
      rw [slotIs]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact mod_ne h (by omega)
      · exact fun e => mod_ne h (by omega) e.symm
    obtain ⟨back, hmut, keep⟩ := lawful_of hM read
    have kept : ∀ j, j < es.length → j ≠ seen.val →
        (met.set slot (rebased «from».val «to».val m)).val[(start.val + j) % met.length]? =
          met.val[(start.val + j) % met.length]? := fun j hj hne => by
      rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm (other j hj hne))]
    have size' : (met.set slot (rebased «from».val «to».val m)).length = met.length := by simp
    obtain ⟨t', met', run, read', out⟩ := ih next _ _ (by omega) (by omega) (keep _ size') (size'.trans size)
      (fun j hj hj' => by rw [size', kept j hj (by omega)]; exact slots j hj (by omega))
      (fun j hj hj' => inside j hj (by omega))
    refine ⟨t', met', ?_, read', out.length.trans size', fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [Queue.rebase_loop]
      simp [more, hat, hslot, read, hm, hpast, hoffset, hmut, hnext, Slice.index_mut_usize, named]
      exact run
    · have := out.before j (by omega)
      rw [size'] at this
      rw [this, kept j (by omega) (by omega)]
    · by_cases this_ : j = seen.val
      · subst this_
        have := out.before seen.val (by omega)
        rw [size'] at this
        rw [this, Slice.set_val_eq, ← slotIs, List.getElem?_set_self (by simpa using slotIn), ← isEntry]
      · have := out.after j hj (by omega)
        rwa [size'] at this

/-- `rebase` names where the runs of the entries from the one with `first`
older ones on lie, `«to»` for `«from»`. -/
theorem rebase_spec (hM : Lawful refM mutM) {q : Queue M P} {first «from» «to» : Usize} {es : List Meta}
    {met : Slice Meta} (read : refM.as_ref q.meta = ok met) (room : q.len.val ≤ met.length)
    (start : q.start.val < met.length) (twice : met.length + met.length ≤ Usize.max) (count : es.length = q.len.val)
    (slots : ∀ j (hj : j < es.length), first.val ≤ j → met.val[(q.start.val + j) % met.length]? = some es[j])
    (few : first.val ≤ q.len.val)
    (inside : ∀ j (hj : j < es.length), first.val ≤ j →
      «from».val ≤ es[j].offset.val + «to».val ∧ es[j].offset.val + «to».val ≤ Usize.max) :
    ∃ t' met', Queue.rebase refM mutM refP mutP q first «from» «to» = ok { q with «meta» := t' } ∧
      refM.as_ref t' = ok met' ∧ Renamed q.start.val first.val «from».val «to».val es met met' := by
  have size := slice_len_val met
  obtain ⟨t', met', run, read', out⟩ := rebase_loop_spec refM mutM hM q.start q.len «from» «to» (Slice.len met) es count
    (by omega) (by omega) (by omega) _ first q.meta met rfl few read size.symm slots inside
  exact ⟨t', met', by simp [Queue.rebase, read, run], read', out⟩

end UdpQueue
