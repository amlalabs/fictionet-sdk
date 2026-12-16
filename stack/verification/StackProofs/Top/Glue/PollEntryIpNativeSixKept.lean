import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame

/-! A packet, a refusal or a release leaves the IPv6 address table of the IP host alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section SixKept

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {R MB : Usize}

/-- `arrive` reads neither the table nor the address limits, but for the link's report on an
address and its parameters. -/
theorem ip_arrive_sixLim (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (below : fictionet_interface_packets.ToIp (Slice U8))
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (x : Configured6) (lim : Usize × Usize) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        mem (withSixLimIp s x lim) now below =
      Std.bind (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        mem s now below) (fun p => ok (p.1, withSixLimIp p.2 x lim)) := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  cases below with
  | Address _ => exact other.elim
  | Parameters _ => exact other.elim
  | Packet packet =>
    cases packet with
    | Ipv4 _ _ => frame_steps [v4_arrive_sixLim]
    | Ipv6 _ _ => frame_steps [host_set_now_sixLim, v6_arrive_sixLim]
    | Failure _ => frame_steps []
  | Unreachable _ =>
    unfold Ip.unreachable Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
    frame_steps []

private theorem keeps_six {s s' : StackDriven.IpState R MB}
    (kept : s' = withSixLimIp s' s.host.six s.host.address_limits) : s'.host.six = s.host.six :=
  congrArg (fun ip => ip.host.six) kept

theorem ip_arrive_keeps_six {s s' : StackDriven.IpState R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (run : (ipTakes R MB).arrive s now below = ok (a, s')) : s'.host.six = s.host.six := by
  have frame := ip_arrive_sixLim (ipMem R MB) s now below other s.host.six s.host.address_limits
  change (ipTakes R MB).arrive s now below = Std.bind ((ipTakes R MB).arrive s now below) _ at frame
  rw [run, Std.bind_ok, ok.injEq] at frame
  exact keeps_six (Prod.mk.inj frame).2

theorem ip_refused_keeps_six {s s' : StackDriven.IpState R MB} {now : U64} {why}
    (run : (ipTakes R MB).refused s now why = ok s') : s'.host.six = s.host.six := by
  have frame := ip_takes_refused_sixLim (ipMem R MB) s now why s.host.six s.host.address_limits
  change (ipTakes R MB).refused s now why = Std.bind ((ipTakes R MB).refused s now why) _ at frame
  rw [run, Std.bind_ok, ok.injEq] at frame
  exact keeps_six frame

theorem ip_release_keeps_six {s s' : StackDriven.IpState R MB} {now : U64} {refused}
    (run : (ipTakes R MB).HoldsInst.release s now refused = ok s') : s'.host.six = s.host.six := by
  have frame := ip_release_sixLim (ipMem R MB) s now refused s.host.six s.host.address_limits
  change (ipTakes R MB).HoldsInst.release s now refused =
    Std.bind ((ipTakes R MB).HoldsInst.release s now refused) _ at frame
  rw [run, Std.bind_ok, ok.injEq] at frame
  exact keeps_six frame

end SixKept

#print axioms ip_arrive_keeps_six
#print axioms ip_refused_keeps_six
#print axioms ip_release_keeps_six

end StackGlue.Poll
