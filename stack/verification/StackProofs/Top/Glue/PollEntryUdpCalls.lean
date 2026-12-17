import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollEgressUdpCalls

/-! The UDP send-error loop stops as soon as the error slot is empty.
It does not make a final idle pull. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A Q X : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) Q X}

local notation "Layers" => Joined R MB TM UM B G C O U P D A
local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Reached" => PollReach tcp udp (pollUdpCallsApi udp tcpApi)

/-- Replay exactly the UDP pulls made while an error is pending.
The TCP API, all other layers, and both reservations are unchanged. -/
theorem udp_error_drain_reaches_joined {joined : Layers} {tick : U64} {next : Udp}
    (drain : UdpSendErrorDrain UdpMem tick joined.upper.second next) :
    Reached joined { joined with upper := { joined.upper with second := next } } := by
  generalize origin : joined.upper.second = start at drain
  induction drain generalizing joined with
  | done _ => cases origin; exact Reach.start
  | @step _ mid _ _ _ _ pull _ ih =>
    cases origin
    obtain ⟨_, read⟩ := pull_once_to_pull UdpMem pull
    let middle : Layers := { joined with upper := { joined.upper with second := mid } }
    exact PollReach.append (udp_report_pull_reaches_joined read) (ih (joined := middle) rfl)

/-- A successful socket failure callback factors into one pair failure
and a sequence of addressed UDP calls, before either transport resumes. -/
theorem socket_failure_then_udp_calls
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s after : sockets.SocketSet TM UM TE B G C O UE U P D A}
    (turn holder : layer.Turn) (lower : Network R MB) (pending : layer.Pending StackDriven.IpReq)
    {tick hop : U64}
    (run : (socketUpper tcp udp).failed_v6 s tick hop = ok after) :
    ∃ pair,
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem).LayerInst.failed_v6
        (socketPair s turn holder) tick hop = ok pair ∧
      Reached ⟨lower, pair, pending⟩ ⟨lower, socketPair after turn holder, pending⟩ := by
  obtain ⟨failed, failure, drain⟩ := socket_failed_v6_drain tcp udp law turn holder run
  refine ⟨_, failure, ?_⟩
  exact udp_error_drain_reaches_joined
    (joined := ⟨lower, { socketPair after turn holder with second := failed }, pending⟩) drain

#print axioms udp_error_drain_reaches_joined
#print axioms socket_failure_then_udp_calls

end StackGlue.Poll
