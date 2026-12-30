import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpNamed
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # The TCP table stays ready through every public call

`NativeMixedDeferredCalls.keeps_tcp_table` carries `TcpTableReady` through a
recorded sequence of public calls. Each TCP handle has the tag `add_tcp` gave
it: tags are never zero, and the Rust type has no public constructor. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open TcpTop (TcpHostSound)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- The clock facts of an interface and the soundness of its TCP host, which a
poll needs to keep the TCP table ready. -/
structure TcpPollReady (tcp : sockets.TcpMemory TM TE B G C O) (s : State) : Prop where
  bound : s.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clock : fictionet_core.clock.micros_to_ms s.ifaceState.now.micros = ok s.ifaceState.stack.last_now
  sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host

/-- `permit_ipv4_bootstrap` leaves the TCP half of the socket set. -/
theorem permit_ipv4_bootstrap_tcp {ss after : Socks} {h : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (answer, after)) : after.tcp = ss.tcp := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => rw [← (Library.ok_pair_inj ran).2]
  | Ok slot =>
    obtain ⟨⟨permitted, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases permitted with
    | Err _ => rw [← (Library.ok_pair_inj ran).2]
    | Ok _ =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      rw [← (Library.ok_pair_inj ran).2]

/-- `end_ipv4_bootstrap` leaves the TCP half of the socket set. -/
theorem end_ipv4_bootstrap_tcp {ss after : Socks} {h : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (answer, after)) : after.tcp = ss.tcp :=
  socketSet_end_ipv4_bootstrap_tcp ran

variable (tcpRows : RowsLawful
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpRows tcpEntries

end StackGlue.Poll
