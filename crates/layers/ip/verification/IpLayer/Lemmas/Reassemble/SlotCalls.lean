import IpLayer.Lemmas.Reassemble.ReasmOpenWf

/-! # What `free`, `abandon` and `ends` may do to the reassembly slots -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_free_slots (laws : MemLaws mem) {i : Usize} (ran : reasm.Reassembly.free mem r i = ok r') :
    SlotsKept mem r.slots r'.slots ∧ r'.count = r.count := by
  unfold reasm.Reassembly.free at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨slots, count, -⟩ := reasm_recount_slots ran
  obtain ⟨read, set⟩ := slot_written laws taken index
  rw [slots, count]
  exact ⟨(set _).kept read ⟨rfl, rfl, rfl, rfl⟩ (fun used => absurd rfl used), rfl⟩

theorem reasm_abandon_slots (laws : MemLaws mem) {i : Usize} (used : SlotUsed mem r.slots i.val)
    (ran : reasm.Reassembly.abandon mem r i = ok r') : SlotsKept mem r.slots r'.slots := by
  walk ran r'
  unfold reasm.Reassembly.abandon
  answer_steps
  rename_i taken _ _ index
  obtain ⟨read, set⟩ := slot_written laws taken index
  obtain ⟨slot, at_, live⟩ := used
  cases at_.unique read
  exact (set _).kept read ⟨rfl, rfl, rfl, rfl⟩ fun _ => live

theorem reasm_ends_slots (laws : MemLaws mem) {i last : Usize} {more b : Bool}
    (ran : reasm.Reassembly.ends mem r i last more = ok (b, r')) : SlotsEdited mem r.slots r'.slots := by
  suffices all : ∀ out, reasm.Reassembly.ends mem r i last more = ok out → SlotsEdited mem r.slots out.2.slots from
    all _ ran
  unfold reasm.Reassembly.ends
  answer_steps
  all_goals (refine slot_edited laws (by assumption) (by assumption) ?_ ?_ <;> [exact ⟨rfl, rfl, rfl, rfl⟩; rfl])

end IpLayerMoves
