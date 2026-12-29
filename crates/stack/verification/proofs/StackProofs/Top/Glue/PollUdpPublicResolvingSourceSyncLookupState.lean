import StackProofs.Top.Glue.PollUdpEgressRuns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryLog

/-! # What a sync tells UDP, and the datagram a failed lookup takes out of a queue -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The datagram `queue_failed_v6` took out of its queue, if any. -/
inductive PublicSourceLost where
  | nothing
  /-- An entry of the public history, which waited for `hop`. -/
  | entry (e : PublicSourceEntry) (hop : U128)
  /-- An ordinary packet, at index `k` of row `slot`. -/
  | packet (slot : Usize) (k : Nat)

/-- The entries still queued. -/
def PublicSourceLost.entries (lost : PublicSourceLost) (entries : List PublicSourceEntry) : List PublicSourceEntry :=
  match lost with
  | .nothing => entries
  | .entry e _ => publicSourceLeft entries e.slot e.pos
  | .packet slot k => publicSourceLeft entries slot k

/-- What the log gains. An ordinary packet is in the log by the pull that reports it. -/
def PublicSourceLost.log : PublicSourceLost → PublicUdpLog
  | .entry e hop => [.source (e.unsentEvent .AddressUnreachable6), .lookup (.refused e.occ hop)]
  | .nothing | .packet .. => []

/-- What the ordinary run gains. -/
def PublicSourceLost.events : PublicSourceLost → List RetainedUdpEvent
  | .packet .. => [coldWildcardRefillEvent]
  | .nothing | .entry .. => []

/-- The refusal of an entry owed after it, when `before` was owed. -/
def PublicSourceLost.refusal (lost : PublicSourceLost)
    (before : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal) :=
  match lost with
  | .nothing => before
  | .entry e _ => some (e.occ, .AddressUnreachable6)
  | .packet .. => none

theorem PublicSourceLost.log_quiet (lost : PublicSourceLost) : lost.log.model = [] ∧ lost.log.sends = [] := by
  rcases lost with _ | ⟨_ | _ | _, _⟩ | _ <;> exact ⟨rfl, rfl⟩

variable {im : IpMemory}

/-- What UDP holds during the sync, at the sizes `z4` and `z6`: the new addresses, and the
stack's sources as they are. Only the source check, last, fills a zero IPv4 source from the
addresses. -/
def udpSyncTold (st : stackOn! lm im) (z4 z6 : Usize) (slots : Nat) : UdpLiveCfg :=
  { s4 := st.sources.1, s6 := st.sources.2, addrs := addressListsOf st.addresses, z4 := z4, z6 := z6
    slotCount := slots }

/-- The UDP configuration a sync from this stack leaves current. -/
def udpSyncLive (st : stackOn! lm im) (slots : Nat) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses), s6 := st.sources.2
    addrs := addressListsOf st.addresses, z4 := st.sizes.1, z6 := st.sizes.2, slotCount := slots }

end StackGlue.Poll
