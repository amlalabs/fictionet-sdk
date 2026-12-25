import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.ClockedSockets

/-! # A reached state with the TCP table's clock moved

Moving `tcp.now` changes no field these facts read: the TCP facts read `tcp.host`, the UDP
facts the UDP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicSourceCarrier.clocked {TM UM TE UE B G C O U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {capacity : Usize}
    {Eligible : UdpSourceHost Addr → PublicSourceOccurrence → SourceCheck → Prop}
    {Aligned : List (PublicSourceOccurrence × Nat) → Option PublicSourceOccurrence → Prop}
    {history : PublicSourceHistory} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (carrier : PublicSourceCarrier udp c₀ facts₀ capacity Eligible Aligned history set) (now : U64) :
    PublicSourceCarrier udp c₀ facts₀ capacity Eligible Aligned history (clockedSockets set now) :=
  ⟨carrier.rows, carrier.table, carrier.eligible, carrier.aligned⟩

variable {p : PublicProfile}

theorem PublicUdpReached.clocked {sockets : p.Sockets} {m : PublicModel p} (reached : PublicUdpReached p sockets m)
    (now : U64) : PublicUdpReached p (clockedSockets sockets now) m :=
  ⟨reached.carrier.clocked now, reached.aligned, reached.ledger, reached.rooms⟩

theorem PublicReached.clocked {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) (now : U64) :
    PublicReached p (state.withSockets (clockedSockets state.sockets now)) m :=
  reached.of_same_link rfl rfl rfl reached.lower reached.tcp (reached.udp.clocked now) reached.crossed reached.synced

#print axioms PublicReached.clocked

end StackGlue.Poll
