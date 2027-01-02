import FictionetLayerIpCounted.Host_room_for_answer
import IpWork.HostKept
import IpWork.Loops.QueueFront
import IpWork.Loops.QueueToFront

/-! # Room for one more message: its work, and what it leaves

A full ring first drops the messages that are too long for their paths. No message is added, so later work reads a ring that owes no more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after last : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

/-- A run of a branch is a run of one of its arms. -/
theorem run_ite_result {α : Type _} {p : Prop} [Decidable p] {yes no : C α} {out : α} {cost : Nat}
    (run : (if p then yes else no).run = ok (out, cost)) : yes.run = ok (out, cost) ∨ no.run = ok (out, cost) := by
  split at run
  · exact .inl run
  · exact .inr run

theorem icmp.Icmp.drop_unfitting.work (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pmtu6 : Slice Pmtu6) (link : U32)
    (clock : U64 × U64) : Bounded (icmp.Icmp.drop_unfitting mem q pmtu6 link clock) (1 + q.len.val * icmp.Icmp.dropRound) := by
  have loop := @icmp.Icmp.drop_unfitting_loop_rounds_le _ _ _ _ _ _ _ _ _ _ _ mem q pmtu6
  unfold icmp.Icmp.drop_unfitting
  bound_done

theorem Host.settle_owed.work (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Bounded (Host.settle_owed mem host now) (100 + host.icmp.len.val * icmp.Icmp.dropRound) := by
  unfold Host.settle_owed
  bound_done_split

theorem Host.place_for_answer.work (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Bounded (Host.place_for_answer mem host now) (110 + host.icmp.len.val * icmp.Icmp.dropRound) := by
  have settle := @Host.settle_owed.work _ _ _ _ _ _ _ _ _ _ _ mem
  unfold Host.place_for_answer
  bound_done_split

theorem Host.settle_owed_kept (run : (Host.settle_owed mem host now).run = ok (after, cost)) : HostKept mem 0 host after := by
  unfold Host.settle_owed at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    obtain ⟨kept, fewer⟩ := icmp.Icmp.drop_unfitting_keeps (by assumption)
    first
    | exact ⟨kept, fewer, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | have ticked := Host.tick_clocked (by assumption)
      exact ⟨kept.trans ticked.queue, ticked.owed.trans fewer, ticked.v4, ticked.routes4, ticked.groups4, ticked.v6, ticked.routes6,
        ticked.groups6⟩

theorem Host.place_for_answer_kept {room : Bool} (run : (Host.place_for_answer mem host now).run = ok ((room, after), cost)) :
    HostKept mem 0 host after := by
  unfold Host.place_for_answer at run
  run_walk run
  cases (Counted.run_pure_value_ok run).1
  rcases run_ite_result (by assumption) with settled | same
  · exact Host.settle_owed_kept settled
  · rw [(Counted.run_pure_value_ok same).1]; exact .refl

/-- Asking the memory for more octets writes no place and adds no message. -/
theorem icmp.Icmp.make_room_keeps {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {kept len : Usize} {room : Bool}
    (run : (icmp.Icmp.make_room mem q kept len).run = ok ((room, next), cost)) : Kept mem q next ∧ next.len = q.len := by
  unfold icmp.Icmp.make_room at run
  run_walk run
  cases (Counted.run_pure_value_ok run).1
  rcases run_ite_result (by assumption) with same | grown
  · rw [(Counted.run_pure_value_ok same).1]
    exact ⟨.refl, rfl⟩
  · unfold icmp.Icmp.grow at grown
    run_walk grown
    all_goals
      rw [(Counted.run_pure_value_ok grown).1]
      exact ⟨.of_queue rfl rfl le_rfl, rfl⟩

theorem Host.room_for_answer_kept {len : Usize} {room : Bool}
    (run : (Host.room_for_answer mem host now len).run = ok ((room, after), cost)) : HostKept mem 0 host after := by
  unfold Host.room_for_answer at run
  run_walk run
  all_goals
    have settled := Host.place_for_answer_kept (by assumption)
    cases (Counted.run_pure_value_ok run).1
    first
    | exact settled
    | obtain ⟨kept, len⟩ := icmp.Icmp.make_room_keeps (by assumption)
      exact settled.trans (.of_queue (n := 0) kept (congrArg (·.val) len).le)

/-- Enough work to settle a full ring, to look for room, and to give an answer its slot in a ring that owes `len` messages. -/
noncomputable def roomForAnswerBound (len : Nat) : Nat := 200 + len * (icmp.Icmp.dropRound + icmp.Icmp.slideRound)

theorem Host.room_for_answer.work (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (len : Usize) :
    Bounded (Host.room_for_answer mem host now len) (200 + host.icmp.len.val * icmp.Icmp.dropRound) := by
  have place := @Host.place_for_answer.work _ _ _ _ _ _ _ _ _ _ _ mem
  unfold Host.room_for_answer
  bound_done_split

/-- The bound pays for looking for room and for the slot of the answer. -/
theorem roomForAnswerBound_slot (len : Nat) :
    200 + len * icmp.Icmp.dropRound + icmp.Icmp.slotBound len = roomForAnswerBound len + 20 := by
  unfold icmp.Icmp.slotBound roomForAnswerBound; rw [Nat.mul_add]; omega

theorem roomForAnswerBound_mono {n m : Nat} (le : n ≤ m) : roomForAnswerBound n ≤ roomForAnswerBound m :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

end fictionet_layer_ip.Counted
