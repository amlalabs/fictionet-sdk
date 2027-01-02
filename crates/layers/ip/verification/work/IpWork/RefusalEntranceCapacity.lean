import IpWork.V4ReportCapacity
import IpWork.V6ReportCapacity
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_c873db1dfe7c0568

/-! # Actual work from the abstract input wrapper length -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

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
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (why : fictionet_core.layer.PairRefusal (fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))
  (fictionet_interface_datagrams.Errored (Slice Std.U8)))
  (fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice Std.U8))))
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused mem self now why)
      (20000 + 1000 * refusalInputLength why +
        v4.reportBound (refusalInputLength why) self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val +
        fictionet_proto_ip.Counted.decodeInputBound (refusalInputLength why) +
        v6.reportBound self.host.v6_len.val self.host.routes6_len.val +
        roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono waits.fits
  have h4 := fun after kept => v4.refused_after (after := after) waits kept
  have h6 := fun after kept => v6.refused_after (after := after) waits kept
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
  bound_walk_split
  bound_prep
  all_goals first
    | exact (Host.tick_clocked (by assumption)).toHostKept
    | try rw [refusal_of_length why _ _ _ (by assumption)]
      simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
      scalar_tac

end fictionet_layer_ip.Counted
