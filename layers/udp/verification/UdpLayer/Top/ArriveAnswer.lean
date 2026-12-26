import UdpLayer.Effect.Arrive
import UdpLayer.Effect.Report

/-! # What UDP hands up as a record arrives

A datagram is queued for its socket, and the program takes it from there. Only an ICMP error comes up at once. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s next : Udp X M P R AD}

/-- What UDP hands up for an arrival is an ICMP error for one of its sockets. -/
theorem takes_arrive_up_icmp (laws : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {now : U64} {below} {report}
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now below = ok (.Up report, next)) : ∃ row sent error sock, report = .Icmp row sent error ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows row = ok (some sock) ∧ sock.port ≠ 0#u16 := by
  cases UdpEffect.arrive_to_run (now := now) run with
  | transport taken => cases taken with | acquiring_branch _ acquisition => cases acquisition
  | error ran => exact UdpLayerSim.report_up mem laws ran

#print axioms takes_arrive_up_icmp

end UdpLayerTop
