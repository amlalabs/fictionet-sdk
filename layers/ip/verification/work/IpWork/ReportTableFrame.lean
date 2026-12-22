import IpWork.HostTableFrame
import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v6_multicast
import FictionetLayerIpCounted.v4_broadcast_of
import FictionetLayerIpCounted.reasm_Reassembly_slot
import FictionetLayerIpCounted.v6_report
import FictionetLayerIpCounted.v6_timed_out
import FictionetLayerIp.Groups.v4_timed_out
import FictionetLayerIpCounted.v4_timed_out

/-! # Table dimensions through composed abstract calls -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

private theorem run_ite_result {α : Type _} {p : Prop} [Decidable p]
    {yes no : C α} {out : α} {cost : Nat}
    (h : (if p then yes else no).run = ok (out, cost)) :
    yes.run = ok (out, cost) ∨ no.run = ok (out, cost) := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem v4.report_table_sizes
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
    out.v4_len = host.v4_len ∧ out.v6_len = host.v6_len ∧
      out.routes4_len = host.routes4_len ∧ out.routes6_len = host.routes6_len ∧
      out.groups4_len = host.groups4_len ∧ out.groups6_len = host.groups6_len := by
  unfold v4.report at hRun
  run_walk hRun
  all_goals
    first
    | have hf := v4.send_table_sizes _ _ _ _ _ _ _ hRun
      exact hf
    | rw [(Counted.run_pure_value_ok hRun).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem v6.report_table_sizes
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
  (invoking : Array (Slice Std.U8) 3#usize) (report : v6.Report6) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (hRun : (v6.report memoryMemoryInst host now cast invoking report).run = ok (out, cost)) :
    out.v4_len = host.v4_len ∧ out.v6_len = host.v6_len ∧
      out.routes4_len = host.routes4_len ∧ out.routes6_len = host.routes6_len ∧
      out.groups4_len = host.groups4_len ∧ out.groups6_len = host.groups6_len := by
  unfold v6.report at hRun
  run_walk hRun
  all_goals
    first
    | rw [(Counted.run_pure_value_ok hRun).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | rcases run_ite_result hRun with hRun | hRun
  all_goals run_walk hRun
  all_goals
    first
    | have hf := v6.send_table_sizes _ _ _ _ _ _ _ _ hRun
      exact hf
    | rw [(Counted.run_pure_value_ok hRun).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem v4.timed_out_table_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (gathered : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («at» : Std.Usize) (_now : Std.U64) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (hRun : (v4.timed_out memoryMemoryInst host gathered «at» _now).run = ok (out, cost)) :
    out.v4_len = host.v4_len ∧ out.v6_len = host.v6_len ∧
      out.routes4_len = host.routes4_len ∧ out.routes6_len = host.routes6_len ∧
      out.groups4_len = host.groups4_len ∧ out.groups6_len = host.groups6_len := by
  unfold v4.timed_out at hRun
  run_walk hRun
  all_goals
    first
    | have hf := v4.send_table_sizes _ _ _ _ _ _ _ hRun
      exact hf
    | rw [(Counted.run_pure_value_ok hRun).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem v6.timed_out_table_sizes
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (gathered : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («at» : Std.Usize) (now : Std.U64) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (hRun : (v6.timed_out memoryMemoryInst host gathered «at» now).run = ok (out, cost)) :
    out.v4_len = host.v4_len ∧ out.v6_len = host.v6_len ∧
      out.routes4_len = host.routes4_len ∧ out.routes6_len = host.routes6_len ∧
      out.groups4_len = host.groups4_len ∧ out.groups6_len = host.groups6_len := by
  unfold v6.timed_out at hRun
  run_walk hRun
  all_goals
    first
    | have hf := v6.report_table_sizes _ _ _ _ _ _ _ _ hRun
      exact hf
    | rw [(Counted.run_pure_value_ok hRun).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end fictionet_layer_ip.Counted
