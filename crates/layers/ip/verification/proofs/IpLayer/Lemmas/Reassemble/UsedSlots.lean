import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import CoreProofs.Lemmas.Loop.Admissible
import IpLayer.Lemmas.V4.SlotFor4

/-! # How many slots a reassembly table uses

`usedSlots mem r` counts them. Ending datagrams and writing in a slot open none (`SlotsFewer`), `free` gives one
back, and `v4.slot_for` opens one at most. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r1 r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The slots in use. -/
def usedAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Set Nat :=
  {i | i < r.count.val ∧ SlotUsed mem r.slots i}

/-- How many slots are in use. -/
noncomputable def usedSlots (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat := (usedAt mem r).ncard

theorem usedAt_finite (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : (usedAt mem r).Finite :=
  (Set.finite_Iio r.count.val).subset fun _ inside => inside.1

/-- A table uses no more slots than it has. -/
theorem usedSlots_le (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : usedSlots mem r ≤ r.count.val := by
  refine (Set.ncard_le_ncard (s := usedAt mem r) (t := Set.Iio r.count.val) (fun _ inside => inside.1)
    (Set.finite_Iio r.count.val)).trans ?_
  rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- A slot in use is one of them. -/
theorem usedSlots_pos {i : Nat} (inside : i < r.count.val) (used : SlotUsed mem r.slots i) : 0 < usedSlots mem r :=
  (Set.ncard_pos (usedAt_finite r)).2 ⟨i, inside, used⟩

/-- `r'` has the slots of `r`, and uses none that `r` did not. -/
structure SlotsFewer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  count : r'.count = r.count
  kept : SlotsKept mem r.slots r'.slots

theorem SlotsFewer.refl (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : SlotsFewer mem r r := ⟨rfl, .refl _⟩

theorem SlotsFewer.trans (first : SlotsFewer mem r r1) (next : SlotsFewer mem r1 r') : SlotsFewer mem r r' :=
  ⟨next.count.trans first.count, first.kept.trans next.kept⟩

/-- A slot that is for an IPv4 datagram was for one before. -/
theorem SlotsFewer.four (fewer : SlotsFewer mem r r') {i : Nat} (here : SlotOf mem r'.slots i .V4) : SlotOf mem r.slots i .V4 :=
  have ⟨slot, at_, busy, version⟩ := here
  have ⟨old, was, life, live⟩ := fewer.kept i slot at_
  ⟨old, was, live busy, life.key ▸ version⟩

theorem SlotsFewer.subset (fewer : SlotsFewer mem r r') : usedAt mem r' ⊆ usedAt mem r := by
  rintro i ⟨inside, slot, read, used⟩
  obtain ⟨old, was, _, live⟩ := fewer.kept i slot read
  exact ⟨fewer.count ▸ inside, old, was, live used⟩

theorem SlotsFewer.le (fewer : SlotsFewer mem r r') : usedSlots mem r' ≤ usedSlots mem r :=
  Set.ncard_le_ncard fewer.subset (usedAt_finite r)

theorem reasm_free_fewer (laws : MemLaws mem) {i : Usize} (ran : reasm.Reassembly.free mem r i = ok r') :
    SlotsFewer mem r r' := ⟨(reasm_free_slots laws ran).2, (reasm_free_slots laws ran).1⟩

/-- `free` ends the use of its slot. -/
theorem reasm_free_unused (laws : MemLaws mem) {i : Usize} (ran : reasm.Reassembly.free mem r i = ok r') :
    ¬ SlotUsed mem r'.slots i.val := by
  unfold reasm.Reassembly.free at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, set⟩ := slot_written laws taken index
  rw [(reasm_recount_slots ran).1]
  rintro ⟨slot, read, used⟩
  cases (set _).here.unique read
  exact used rfl

/-- `free` of a slot in use gives one back. -/
theorem reasm_free_lt (laws : MemLaws mem) {i : Usize} (inside : i.val < r.count.val)
    (used : SlotUsed mem r.slots i.val) (ran : reasm.Reassembly.free mem r i = ok r') :
    usedSlots mem r' < usedSlots mem r :=
  Set.ncard_lt_ncard ⟨(reasm_free_fewer laws ran).subset, fun all =>
    reasm_free_unused laws ran (all ⟨inside, used⟩).2⟩ (usedAt_finite r)

/-! ## Ending datagrams -/

section Expiry
variable {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem ip_end_slot_fewer (laws : MemLaws mem) {i : Usize} {now : U64} (ran : Ip.end_slot mem ip i now = ok ip') :
    SlotsFewer mem ip.reasm ip'.reasm := by
  unfold Ip.end_slot at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact reasm_free_fewer laws free

/-- The table in what `expire_loop` returns. -/
private def loopTable {A C : Type} (out : A × Re × Sl × Usize × Usize × Usize × U64 × C) :
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  ⟨out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1⟩

private theorem expire_loop_fewer (laws : MemLaws mem) {now : U64} :
    ∀ (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) i out,
      Ip.expire_loop mem ip now i = ok out → SlotsFewer mem ip.reasm (loopTable out) := by
  apply Ip.expire_loop.fixpoint_induct mem now
    (motive := fun f => ∀ ip i out, f ip i = ok out → SlotsFewer mem ip.reasm (loopTable out))
  · exact Loop.answers_admissible2 _
  · intro f ih ip i out ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨next, ended, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      have first : SlotsFewer mem ip.reasm next.reasm := by
        split at ended
        · exact ip_end_slot_fewer laws ended
        · cases Library.ok_inj ended; exact .refl _
      exact first.trans (ih _ _ _ ran)
    · cases Library.ok_inj ran; exact .refl _

theorem ip_expire_fewer (laws : MemLaws mem) {now : U64} (ran : Ip.expire mem ip now = ok ip') :
    SlotsFewer mem ip.reasm ip'.reasm := by
  unfold Ip.expire at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, loop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact expire_loop_fewer laws _ _ _ loop

theorem ip_expire_key_fewer (laws : MemLaws mem) {key : reasm.Key} {now : U64}
    (ran : Ip.expire_key mem ip key now = ok ip') : SlotsFewer mem ip.reasm ip'.reasm := by
  unfold Ip.expire_key at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact ip_expire_fewer laws ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · exact ip_end_slot_fewer laws ran
    · cases Library.ok_inj ran; exact .refl _

end Expiry

/-! ## The slot of a new datagram -/

/-- Every reading of slot `i` says `P`. -/
def SlotSays (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (slots : Sl) (i : Nat) (P : reasm.Slot → Prop) : Prop :=
  ∀ slot, SlotAt mem slots i slot → P slot

/-- No first fragment, and no last one. -/
def NoEnds (slot : reasm.Slot) : Prop := slot.head = 0#usize ∧ slot.total = reasm.UNKNOWN

private theorem open_says (laws : MemLaws mem) {key : reasm.Key} {now timeout : U64} {i : Usize}
    (ran : reasm.Reassembly.open mem r key now timeout = ok (i, r')) :
    r' = r ∨ SlotSays mem r'.slots i.val NoEnds := by
  suffices all : ∀ out, reasm.Reassembly.open mem r key now timeout = ok out →
      out.2 = r ∨ SlotSays mem out.2.slots out.1.val NoEnds from all _ ran
  unfold reasm.Reassembly.open
  answer_steps
  all_goals first
    | exact .inl rfl
    | exact .inr fun slot read =>
        ((slot_written laws (by assumption) (by assumption)).2 _).here.unique read ▸ ⟨rfl, rfl⟩

/-- `slot_for` finds a slot of the table and uses no new one, or opens one with no fragment. -/
theorem slot_for_used (laws : MemLaws mem) {key : reasm.Key} {setting now : U64} {i : Usize}
    (ran : v4.slot_for mem r key now (slotTimeout setting key.version) = ok (i, r')) :
    SlotsFewer mem r r' ∨ SlotSays mem r'.slots i.val NoEnds := by
  unfold v4.slot_for at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran <;> cases Library.ok_inj ran <;> exact .inl (.refl _)
  obtain ⟨⟨_, r1⟩, opened, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · cases Library.ok_inj ran
    rcases open_says laws opened with rfl | new
    exacts [.inl (.refl _), .inr new]
  · rename_i full
    obtain ⟨found, none_⟩ := reasm_open_slots laws opened
    cases none_ (found.count ▸ full)
    unfold reasm.Reassembly.open_oldest at ran
    split at ran
    · cases Library.ok_inj ran; exact .inl (.refl _)
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; exact .inl (.refl _)
    obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
    rcases open_says laws ran with rfl | new
    exacts [.inl (reasm_free_fewer laws free), .inr new]

end IpLayerMoves
