import IpWork.QueueFrontCalls
import IpWork.SettlementCapacityFrame
import FictionetLayerIpCounted.Host_room_for_answer

/-! # Work and dimensions of checking room for an answer -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- One tick for the check and enough work to settle a full queue. -/
noncomputable def roomForAnswerBound (len : Nat) : Nat :=
  103 + len * icmp.Icmp.dropRound

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem roomForAnswerBound_mono {n m : Nat} (le : n ≤ m) :
    roomForAnswerBound n ≤ roomForAnswerBound m := by
  unfold roomForAnswerBound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem Host.room_for_answer.work (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Bounded (Host.room_for_answer mem host now) (roomForAnswerBound host.icmp.len.val) := by
  have hs := Host.settle_owed.work mem host now
  unfold Host.room_for_answer roomForAnswerBound
  bound_done_split

/-- The room check either leaves the host alone or runs queue settlement. -/
theorem Host.room_for_answer_ran {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
    {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {room : Bool} {cost : Nat}
    (run : (Host.room_for_answer mem host now).run = ok ((room, settled), cost)) :
    settled = host ∨ ∃ spent, (Host.settle_owed mem host now).run = ok (settled, spent) := by
  unfold Host.room_for_answer at run
  iterate 2 obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, checked, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain rfl : settled = _ := congrArg Prod.snd (Counted.run_pure_value_ok run).1
  split at checked
  · exact .inr ⟨_, checked⟩
  · exact .inl (Counted.run_pure_value_ok checked).1

theorem Host.room_for_answer_sizes (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (answer : Bool × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cost : Nat)
    (run : (Host.room_for_answer mem host now).run = ok (answer, cost)) :
    answer.2.icmp.size = host.icmp.size ∧
      answer.2.v4_len = host.v4_len ∧ answer.2.routes4_len = host.routes4_len ∧
      answer.2.groups4_len = host.groups4_len ∧
      answer.2.v6_len = host.v6_len ∧ answer.2.routes6_len = host.routes6_len := by
  rcases answer with ⟨room, settled⟩
  rcases Host.room_for_answer_ran run with rfl | ⟨_, ran⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨size, v4, r4, g4, v6, r6, _⟩ := Host.settle_owed_capacity_sizes mem host now ran
    exact ⟨size, v4, r4, g4, v6, r6⟩

theorem Host.room_for_answer_queue_len_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {room : Bool} {cost : Nat}
    (run : (Host.room_for_answer mem host now).run = ok ((room, settled), cost)) :
    settled.icmp.len.val ≤ host.icmp.len.val := by
  rcases Host.room_for_answer_ran run with rfl | ⟨_, ran⟩
  · exact le_rfl
  · exact Host.settle_owed_queue_len_le mem host now ran

end fictionet_layer_ip.Counted
