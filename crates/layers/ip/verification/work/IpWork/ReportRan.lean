import FictionetLayerIpCounted.v4_report

/-! # What a counted run of `v4.report` leaves

The host as it was, or with the IPv4 error rate limit moved, or what `v4.send`
made of that. The frames of `v4.report` read this. -/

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
    (∃ limit, out = { host with limit4 := limit }) ∨
      ∃ limit ends quote spent,
        (v4.send memoryMemoryInst { host with limit4 := limit } ends error quote).run =
          ok (out, spent) := by
  unfold v4.report at hRun
  run_walk hRun
  all_goals
    first
    | exact Or.inr ⟨_, _, _, _, hRun⟩
    | exact Or.inl ⟨_, (Counted.run_pure_value_ok hRun).1⟩

end fictionet_layer_ip.Counted
