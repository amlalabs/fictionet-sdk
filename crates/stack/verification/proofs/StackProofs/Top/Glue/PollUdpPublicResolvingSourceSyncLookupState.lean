import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupLog
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # Lookups, failed lookups and the sync on the public history: the results

Each structure says what one native call returned and gives the history at the
sockets it returned. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The refusal owed after `first` left. With nothing taken it is the one before. -/
def publicSourceRefusalAfter
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    List PublicSourceDrop → Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)
  | [] => refusal
  | d :: _ => d.occ.map fun occ => (occ, .AddressUnreachable6)

/-- The run's events when an ordinary packet whose lookup had failed left. -/
def publicSourceRefillEvents (first : List PublicSourceDrop) : List RetainedUdpEvent :=
  first.flatMap fun d => if d.occ.isNone then [coldWildcardRefillEvent] else []

variable {R MB : Usize}

/-- The run's events when the pull hands up the ordinary refusal `why`. -/
def publicSourceDeliverEvents
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  if refusal.isNone then
    [.configured (.pull (.reportPull none)), coldWildcardDeliverEvent (ipSendRefusalOf why)]
  else []

/-- What UDP holds during the sync, at the sizes `z4` and `z6`: the new addresses, and the
stack's sources as they are. Only the source check, last, fills a zero IPv4 source from the
addresses. -/
def udpSyncTold {R MB : Usize} (st : Stack R MB) (z4 z6 : Usize) : UdpLiveCfg :=
  { s4 := st.sources.1, s6 := st.sources.2, addrs := addressListsOf st.addresses, z4 := z4, z6 := z6 }

end StackGlue.Poll
