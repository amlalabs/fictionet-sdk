import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # The slots of the table that are not due

`NoneDue`: no reassembly in the first slots is past its deadline. `Ip::expire` makes it hold slot by slot. When it
holds of them all, no reassembly is due (`entries_not_due`) and the table's next wake is later (`earliest_after`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {clock n : Nat} {slots : Slice reasm.Slot}

theorem minWake_gt_of_all (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max)
    (hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline) :
    t < minWake slots U64.max := by
  have haux : ∀ (l : List reasm.Slot) (acc : Nat),
      t < acc → (∀ sl ∈ l, sl.phase.isActive = true → t < slotWake sl.deadline) →
      t < minWake l acc := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons sl rest ih =>
      intro acc hacc hmem
      unfold minWake; simp only [List.foldl_cons]
      apply ih
      · split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hmem sl List.mem_cons_self hc.1
        · exact hacc
      · intro s hs; exact hmem s (List.mem_cons_of_mem _ hs)
  exact haux slots U64.max ht hall

/-- None of the first `n` slots of the table `r` holds a reassembly due at `clock`. -/
def NoneDue (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (clock n : Nat) : Prop :=
  ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots →
    ∀ j < n, ∀ (inside : j < slots.val.length), (slots.val[j]'inside).phase.isActive = true →
      clock < (slots.val[j]'inside).first.val + (slots.val[j]'inside).timeout_ms.val

theorem NoneDue.zero : NoneDue mem r clock 0 := fun _ _ _ low => absurd low (Nat.not_lt_zero _)

theorem NoneDue.earlier {clock' : Nat} (none_ : NoneDue mem r clock n) (le : clock' ≤ clock) : NoneDue mem r clock' n :=
  fun slots read j low inside active => Nat.lt_of_le_of_lt le (none_ slots read j low inside active)

/-- The next slot is not due either. -/
theorem NoneDue.next (none_ : NoneDue mem r clock n)
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots) (inside : n < slots.val.length)
    (here : ¬ ((slots.val[n]'inside).phase.isActive = true ∧
      (slots.val[n]'inside).first.val + (slots.val[n]'inside).timeout_ms.val ≤ clock)) :
    NoneDue mem r clock (n + 1) := by
  intro slots' read' j low inside' active
  obtain rfl := Library.ok_inj (read.symm.trans read')
  rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
  · exact none_ _ read j low inside' active
  · exact Nat.lt_of_not_le fun due => here ⟨active, due⟩

/-- The next slot was freed. -/
theorem NoneDue.freed (none_ : NoneDue mem r clock n)
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots) (inside : n < slots.val.length)
    (freed : ∀ slots1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok slots1 →
      slots1.val = slots.val.set n { slots.val[n]'inside with phase := .Free }) :
    NoneDue mem r1 clock (n + 1) := by
  intro slots1 read1 j low inside1 active
  have set_ := freed slots1 read1
  by_cases same : j = n
  · subst same
    simp only [set_, List.getElem_set_self] at active
    cases active
  · have old : j < slots.val.length := by simpa [set_] using inside1
    have kept : slots1.val[j]'inside1 = slots.val[j]'old := by simp only [set_, List.getElem_set_ne (Ne.symm same)]
    rw [kept] at active ⊢
    exact none_ slots read j (by omega) old active

variable {cfg : HostConfig} {entries : List (Host.Key × Host.Reassembly)}

/-- Every reassembly of the table is due no earlier than `r.earliest`, which is a time. -/
theorem ReasmInv.earliest_le (table : ReasmInv mem cfg r entries) :
    ∀ e ∈ entries, r.earliest.val ≤ e.2.deadline ∧ r.earliest.val < U64.max := by
  intro e member
  obtain ⟨slots, octets, slices⟩ := table.wf.memSlices
  obtain ⟨earliest, _, find⟩ := table.matchSlices slots octets slices.slots_ref slices.memory_ref
  obtain ⟨i, slot⟩ := find e.1 e.2 member
  have least := minWake_le_mem _ _
    (List.mem_take_iff_getElem.mpr ⟨i, lt_min slot.lt_count slot.lt_len, rfl⟩) slot.active
  have deadline := slot.slot_matches.deadlineEq
  have most : (slots.val[i]'slot.lt_len).deadline.val ≤ U64.max := by scalar_tac
  have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
  rw [earliest]
  unfold slotWake at least
  split at least <;> omega

theorem entries_not_due (table : ReasmInv mem cfg r entries) (none_ : NoneDue mem r clock r.count.val) :
    ∀ e ∈ entries, clock < e.2.deadline := by
  intro e member
  obtain ⟨slots, octets, slices⟩ := table.wf.memSlices
  obtain ⟨_, _, find⟩ := table.matchSlices slots octets slices.slots_ref slices.memory_ref
  obtain ⟨i, slot⟩ := find e.1 e.2 member
  have late := none_ slots slices.slots_ref i slot.lt_count slot.lt_len slot.active
  rwa [slot.slot_matches.firstEq, ← slot.slot_matches.timeoutEq] at late

theorem earliest_after (table : ReasmInv mem cfg r entries) (none_ : NoneDue mem r clock r.count.val)
    (low : clock < U64.max - 1) : clock < r.earliest.val := by
  obtain ⟨slots, octets, slices⟩ := table.wf.memSlices
  obtain ⟨earliest, match_, _⟩ := table.matchSlices slots octets slices.slots_ref slices.memory_ref
  rw [earliest]
  refine minWake_gt_of_all _ _ (by omega) fun slot member active => ?_
  obtain ⟨j, short, rfl⟩ := List.getElem_of_mem member
  rw [List.length_take] at short
  rw [List.getElem_take] at active ⊢
  obtain ⟨entry, _, same⟩ := match_ j (by omega) (by omega) active
  have late := none_ slots slices.slots_ref j (by omega) (by omega) active
  rw [same.firstEq, ← same.timeoutEq] at late
  have deadline := same.deadlineEq
  unfold slotWake
  split_ifs <;> omega

end IpLayerReassemble
