import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderTurn
import StackProofs.Top.Glue.PollRefusedLoop

/-! # The device calls of the egress loop -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The whole egress loop, with the drain it starts with and the phases it resumes. -/
theorem egress_loop_recorded {driver : device.Device D} {now : fictionet_core.Time} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp udpEmpty : Bool}
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    PublicRecordedRun driver now start.dev out.dev fun a b =>
      EgressLoopRun (recordingDevice driver) now tcp udp isIp udpEmpty (start.recorded a) (out.recorded b) before
        changed :=
  let ⟨_, _, run⟩ := egress_loop_answered run
  run.recorded

#print axioms egress_loop_recorded

end StackGlue.Poll
