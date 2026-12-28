import IpWork.ReportRoomWork
import FictionetLayerIpCounted.v4_report

/-! # What a counted run of `v4.report` leaves

Before the room check the report can leave the host as it was. After the check,
the report tests the rate limit on the settled host if there is room. The frames
of `v4.report` read this. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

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
  (cast : fictionet_interface_packets.LinkCast)
  (h : fictionet_proto_ip.ipv4.Header) (d : Slice Std.U8)
  (error : fictionet_proto_ip.icmp.Message) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (hRun : (v4.report memoryMemoryInst host now cast h d error).run = ok (out, cost)) :
    out = host ∨
      ∃ room settled roomCost,
        (Host.room_for_error memoryMemoryInst host now).run = ok ((room, settled), roomCost) ∧
          ((room = false ∧ out = settled) ∨
            (room = true ∧ ∃ allowed limit rateCost,
              (icmp.Limit.take settled.limit4 now).run = ok ((allowed, limit), rateCost) ∧
                ((allowed = false ∧ out = { settled with limit4 := limit }) ∨
                  (allowed = true ∧ ∃ quote spent,
                    (v4.send memoryMemoryInst { settled with limit4 := limit }
                      (h.destination, h.source) error quote).run = ok (out, spent))))) := by
  unfold v4.report at hRun
  run_walk hRun
  all_goals
    first
    | exact .inl (Counted.run_pure_value_ok hRun).1
    | refine .inr ⟨_, _, _, by assumption, .inl ⟨?_, (Counted.run_pure_value_ok hRun).1⟩⟩
      exact Bool.eq_false_iff.mpr (by assumption)
    | refine .inr ⟨_, _, _, by assumption, .inr ⟨by assumption, _, _, _, by assumption,
        .inl ⟨?_, (Counted.run_pure_value_ok hRun).1⟩⟩⟩
      exact Bool.eq_false_iff.mpr (by assumption)
    | exact .inr ⟨_, _, _, by assumption, .inr ⟨by assumption, _, _, _, by assumption,
        .inr ⟨by assumption, _, _, hRun⟩⟩⟩

end fictionet_layer_ip.Counted
