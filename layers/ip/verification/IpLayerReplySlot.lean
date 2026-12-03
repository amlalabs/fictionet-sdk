import IpLayerQueue

/-! # The place for a reply (`Icmp::reply_room`, `Icmp::reply_slot`)

A message owed in answer to one received (an echo reply or an error) never
takes the last free place of a queue of two or more: that place stays for the
host's own IGMP and MLD reports (`Icmp::reply_room`). `Icmp::reply_slot` is
`Icmp::slot` when there is such room, and no place otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerQueue

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The queue has room for a reply (`Icmp::reply_room`): a free place, and
not the last one of a queue of two or more. -/
def ReplyRoom {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop :=
  if q.count.val < 2 then q.len.val < q.count.val else q.len.val + 1 < q.count.val

instance {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Decidable (ReplyRoom q) := by
  unfold ReplyRoom; infer_instance

/-- Room for a reply is room in the queue. -/
theorem ReplyRoom.lt {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (h : ReplyRoom q) :
    q.len.val < q.count.val := by
  unfold ReplyRoom at h; split_ifs at h <;> omega

theorem reply_room_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max) :
    icmp.Icmp.reply_room mem q = ok (decide (ReplyRoom q)) := by
  obtain ⟨hc, _, hl, _⟩ := h
  unfold icmp.Icmp.reply_room ReplyRoom
  by_cases h2 : q.count < 2#usize
  · have h2' : q.count.val < 2 := h2
    simp only [h2, h2', ↓reduceIte]
    congr 1
  · have h2' : ¬ q.count.val < 2 := h2
    simp only [h2, h2', ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by
      have : (1#usize : Usize).val = 1 := rfl
      omega))
    rw [hi, bind_ok]
    congr 1
    have : (1#usize : Usize).val = 1 := rfl
    exact decide_eq_decide.mpr (show i.val < q.count.val ↔ _ by omega)

/-- Without room for a reply, `Icmp::reply_slot` gives no place and leaves the queue. -/
theorem reply_slot_none {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max) (hno : ¬ ReplyRoom q) :
    ∃ back, icmp.Icmp.reply_slot mem q = ok (none, back) ∧ ∀ o, back o = q := by
  refine ⟨fun _ => q, ?_, fun _ => rfl⟩
  unfold icmp.Icmp.reply_slot
  rw [reply_room_spec mem q fs h hadd, bind_ok]
  simp [hno]

/-- With room for a reply, `Icmp::reply_slot` is `Icmp::slot`. -/
theorem reply_slot_room {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max) (hroom : ReplyRoom q) :
    icmp.Icmp.reply_slot mem q = icmp.Icmp.slot mem q := by
  unfold icmp.Icmp.reply_slot
  rw [reply_room_spec mem q fs h hadd, bind_ok]
  simp [hroom]

end IpLayerQueue
