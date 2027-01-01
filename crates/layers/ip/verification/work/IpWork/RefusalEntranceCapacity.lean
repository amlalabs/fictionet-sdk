import IpWork.V4ReportCapacity
import IpWork.V6ReportCapacity
import IpWork.TickCapacityFrame
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_c873db1dfe7c0568

/-! # Actual work from the abstract input wrapper length -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

def refusalInputLength (why : fictionet_core.layer.PairRefusal (fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))
  (fictionet_interface_datagrams.Errored (Slice Std.U8)))
  (fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice Std.U8)))) : Nat :=
  match why with
  | .Refused r => r.datagram.packet.length
  | .Neither (.Upward (.Transport _ d)) => d.packet.length
  | .Neither (.Upward (.Error _ e)) => e.packet.length
  | .Neither (.ProbeDue _ _) => 0

theorem refusal_of_length
  (why : fictionet_core.layer.PairRefusal (fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))
  (fictionet_interface_datagrams.Errored (Slice Std.U8)))
  (fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))))
  (d : fictionet_interface_datagrams.Datagram (Slice U8)) (r : Refused) (cost : Nat)
  (h : (refusal_of why).run = ok (some (d, r), cost)) :
    d.packet.length = refusalInputLength why := by
  unfold refusal_of at h
  run_walk h
  all_goals
    have he := (Counted.run_pure_ok h).1
    first
    | simp only [Option.some.injEq, Prod.mk.injEq] at he
      exact congrArg (fun d => d.packet.length) he.1
    | cases he

theorem Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (why : fictionet_core.layer.PairRefusal (fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))
  (fictionet_interface_datagrams.Errored (Slice Std.U8)))
  (fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))))
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused memoryMemoryInst self now why)
      (20000 + 1000 * refusalInputLength why +
        v4.reportBound (refusalInputLength why) self.host.icmp.size.val self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val +
        fictionet_proto_ip.Counted.decodeInputBound (refusalInputLength why) +
        v6.reportBound self.host.icmp.size.val self.host.v6_len.val self.host.routes6_len.val +
        roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono fits
  have h4 := v4.refused_capacity_work memoryMemoryInst
  have h6 := v6.refused_capacity_work memoryMemoryInst
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
  bound_walk_split
  bound_prep
  all_goals
    try
      have hf := Host.tick_capacity_sizes memoryMemoryInst self.host now (by assumption)
      rcases hf with ⟨hs, hv4, hr4, hg4, hv6, hr6, _⟩
    try
      have hl := refusal_of_length why _ _ _ (by assumption)
      rw [hl]
    try rw [hs, hv4, hr4, hg4, hv6, hr6]
    try
      have length := Host.tick_queue_len memoryMemoryInst self.host now (by assumption)
      rw [length] at *
    try simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
    scalar_tac

end fictionet_layer_ip.Counted
