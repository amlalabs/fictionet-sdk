import UdpLayer.Lemmas.QueueRebase

/-! # Moving a queue's oldest entries one place on

`Queue::move_entries` writes the oldest entries one place on, over the entry
after them (`move_entries_spec`). This is the only file that opens it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The entries `met'` that moving the oldest ones, `olds`, one place on
leaves of `met`, their runs `gap` octets further on; the oldest is at `start`. -/
structure Shifted (start gap : Nat) (olds : List Meta) (met met' : Slice Meta) : Prop where
  /-- As many places. -/
  length : met'.length = met.length
  /-- Each is one place on. -/
  moved : ∀ j (hj : j < olds.length), met'.val[(start + (j + 1)) % met.length]? = some (UdpQueue.moved gap olds[j])
  /-- The places after them are as they were. -/
  after : ∀ j, olds.length < j → j < met.length →
    met'.val[(start + j) % met.length]? = met.val[(start + j) % met.length]?

/-- `move_entries`'s loop with `olds` still to move. -/
private theorem move_entries_loop_spec (hM : Lawful refM mutM) (start gap entries : Usize)
    (at_ : start.val < entries.val) (twice : entries.val + entries.val ≤ Usize.max) :
    ∀ (olds : List Meta) (count : Usize) (t : M) (met : Slice Meta), count.val = olds.length →
      olds.length < entries.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < olds.length), met.val[(start.val + j) % met.length]? = some olds[j]) →
      (∀ m ∈ olds, m.offset.val + gap.val ≤ Usize.max) →
      ∃ t' met', Queue.move_entries_loop refM mutM t start gap entries count = ok t' ∧ refM.as_ref t' = ok met' ∧
        Shifted start.val gap.val olds met met' := by
  intro olds
  induction olds using List.reverseRecOn with
  | nil =>
    intro count t met isCount _ read _ _ _
    refine ⟨t, met, ?_, read, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    rw [Queue.move_entries_loop]
    have : ¬ count > 0#usize := by scalar_tac
    simp [this]
  | append_singleton olds m ih =>
    intro count t met isCount few read size slots inside
    rw [List.length_append, List.length_singleton] at isCount few
    have more : count > 0#usize := by scalar_tac
    obtain ⟨past, hpast, pastVal⟩ := ok_of_spec (Usize.add_spec (x := start) (y := count) (by omega))
    obtain ⟨at', hat, atVal⟩ := ok_of_spec (Usize.sub_spec (x := past) (y := 1#usize) (by scalar_tac))
    have atIs : at'.val = start.val + olds.length := by
      have := atVal.1
      have one : (1#usize).val = 1 := rfl
      omega
    obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec at' entries (by omega)
    obtain ⟨over, hover, overVal⟩ := wrap_slot_spec past entries (by omega)
    have overIs : over.val = (start.val + (olds.length + 1)) % met.length := by rw [overVal, size, pastVal, isCount]
    have slotIn : slot.val < met.length := by rw [slotVal, size]; exact Nat.mod_lt _ (by omega)
    have overIn : over.val < met.length := by rw [overIs]; exact Nat.mod_lt _ (by omega)
    obtain ⟨m₀, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met slot slotIn)
    obtain rfl : m₀ = m := by
      have := slots olds.length (by simp)
      rw [← atIs, size, ← slotVal, List.getElem?_eq_getElem slotIn, Option.some.injEq] at this
      exact mVal.trans (this.trans (by simp))
    obtain ⟨offset, hoffset, offsetVal⟩ := ok_of_spec (Usize.add_spec (x := m₀.offset) (y := gap)
      (inside m₀ (by simp)))
    obtain ⟨back, hmut, keep⟩ := lawful_of hM read
    obtain ⟨met₁, hwritten, written⟩ := ok_of_spec (Slice.update_spec met over { m₀ with offset := offset } overIn)
    rw [placedAt_eq offsetVal] at hwritten written
    obtain ⟨left, hleft, leftVal⟩ := ok_of_spec (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
    have leftIs : left.val = olds.length := by
      have := leftVal.1
      have one : (1#usize).val = 1 := rfl
      omega
    have size' : met₁.length = met.length := by rw [written]; simp
    have kept : ∀ j, j < met.length → j ≠ olds.length + 1 →
        met₁.val[(start.val + j) % met.length]? = met.val[(start.val + j) % met.length]? := by
      intro j hj hne
      have : over.val ≠ (start.val + j) % met.length := by
        rw [overIs]
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact fun e => mod_ne h (by omega) e.symm
        · exact mod_ne h hj
      rw [written, Slice.set_val_eq, List.getElem?_set_ne this]
    obtain ⟨t', met', run, read', out⟩ := ih left (back met₁) met₁ leftIs (by omega) (keep _ size') (size'.trans size)
      (fun j hj => by
        rw [size', kept j (by omega) (by omega), slots j (by simp; omega), List.getElem_append_left hj])
      (fun e he => inside e (List.mem_append_left _ he))
    refine ⟨t', met', ?_, read', out.length.trans size', fun j hj => ?_, fun j low hj => ?_⟩
    · rw [Queue.move_entries_loop]
      simp [more, read, hpast, hat, hslot, hm, hoffset, hmut, hover, placedAt_eq offsetVal, hwritten, hleft]
      exact run
    · by_cases last : j = olds.length
      · subst last
        have := out.after (olds.length + 1) (by omega) (by omega)
        rw [size'] at this
        rw [this, ← overIs, written, Slice.set_val_eq, List.getElem?_set_self (by simpa using overIn)]
        simp [moved]
      · have inOlds : j < olds.length := by simp at hj; omega
        have := out.moved j inOlds
        rw [size'] at this
        rw [this, List.getElem_append_left inOlds]
    · rw [List.length_append, List.length_singleton] at low
      have := out.after j (by omega) (by omega)
      rw [size'] at this
      rw [this, kept j hj (by omega)]

/-- `move_entries` moves the oldest entries, `olds`, one place on. -/
theorem move_entries_spec (hM : Lawful refM mutM) {q : Queue M P} {count gap : Usize} {olds : List Meta}
    {met : Slice Meta} (read : refM.as_ref q.meta = ok met) (isCount : count.val = olds.length)
    (few : olds.length < met.length) (start : q.start.val < met.length)
    (twice : met.length + met.length ≤ Usize.max)
    (slots : ∀ j (hj : j < olds.length), met.val[(q.start.val + j) % met.length]? = some olds[j])
    (inside : ∀ m ∈ olds, m.offset.val + gap.val ≤ Usize.max) :
    ∃ t' met', Queue.move_entries refM mutM refP mutP q count gap = ok { q with «meta» := t' } ∧
      refM.as_ref t' = ok met' ∧ Shifted q.start.val gap.val olds met met' := by
  have size := slice_len_val met
  obtain ⟨t', met', run, read', out⟩ := move_entries_loop_spec refM mutM hM q.start gap (Slice.len met) (by omega)
    (by omega) olds count q.meta met isCount (by omega) read size.symm slots inside
  exact ⟨t', met', by simp [Queue.move_entries, read, run], read', out⟩

end UdpQueue
