import IpWork.ReportRoomWork
import FictionetLayerIpCounted.v4_report

/-! # What a counted run of `v4.report` leaves

Before the room check the report can leave the host as it was. After the check it
leaves the settled host, with the IPv4 error rate limit moved or not, or what
`v4.reply_to` made of that. The frames of `v4.report` read this. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- A run of an `if` is a run of one of its sides. -/
theorem run_ite_result {α : Type _} {p : Prop} [Decidable p]
    {yes no : C α} {out : α} {cost : Nat}
    (h : (if p then yes else no).run = ok (out, cost)) :
    yes.run = ok (out, cost) ∨ no.run = ok (out, cost) := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem v4.report_ran
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (cast : fictionet_interface_packets.LinkCast × Bool)
  (h : fictionet_proto_ip.ipv4.Header) (d : Slice Std.U8)
  (error : fictionet_proto_ip.icmp.Message) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (hRun : (v4.report memoryMemoryInst host now cast h d error).run = ok (out, cost)) :
    out = host ∨
      ∃ room settled roomCost,
        (Host.room_for_error memoryMemoryInst host now).run = ok ((room, settled), roomCost) ∧
          (out = settled ∨ ∃ limit, out = { settled with limit4 := limit } ∨
            ∃ hop quote spent,
              (v4.reply_to memoryMemoryInst { settled with limit4 := limit }
                (h.destination, h.source) hop error quote).run = ok (out, spent)) := by
  obtain ⟨cast, _ | _⟩ := cast
  all_goals
    unfold v4.report at hRun
    simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value, Counted.c_bind_assoc] at hRun
  all_goals run_walk hRun
  all_goals
    first
    | exact .inl (Counted.run_pure_value_ok hRun).1
    | exact .inr ⟨_, _, _, by assumption, .inl (Counted.run_pure_value_ok hRun).1⟩
    | exact .inr ⟨_, _, _, by assumption, .inr ⟨_, .inl (Counted.run_pure_value_ok hRun).1⟩⟩
    | exact .inr ⟨_, _, _, by assumption, .inr ⟨_, .inr ⟨_, _, _, hRun⟩⟩⟩

end fictionet_layer_ip.Counted
