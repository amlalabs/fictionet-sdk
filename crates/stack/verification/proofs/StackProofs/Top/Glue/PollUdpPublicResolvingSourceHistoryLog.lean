import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEntry
import StackProofs.Top.Glue.PollPublicUdpFacadeHistory
import StackProofs.Top.Glue.UdpOptionsFit

/-! # One chronological log of the public UDP boundary

- `.send`: an accepted public `send_slice`, with everything it asked for and the
  source and check native code queued it with. Its DF mode is the caller's,
  `Want` included. What IP later does with `Want` is not part of it.
- `.model`: one item of the layer boundary, or of an ordinary SEND. These are the
  items `publicUdpReading` reads.
- `.source`: what native code did with a wildcard or a datagram from a named
  source.
- `.lookup`: an IPv6 lookup such an entry waits for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- An accepted public `send_slice`: the row of the handle, what the caller
gave, the options of the socket, and the source and check native code found. -/
structure PublicUdpSend where
  slot : Usize
  to_ : sockets.udp.UdpTo
  srcPort : U16
  /-- Its IP options, and its data behind them. -/
  payload : List U8
  /-- How many octets of options. -/
  count : fictionet_interface_datagrams.Leading
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  /-- The local address queued. Zero leaves the source to the interface. -/
  source : addresses.Address
  check : SourceCheck
  fit : UdpOptionsFit to_.remote.address count payload.length

def PublicUdpSend.options (s : PublicUdpSend) : List U8 := s.payload.take s.count.len.val

theorem PublicUdpSend.options_length (s : PublicUdpSend) : s.options.length = s.count.len.val :=
  (List.length_take ..).trans (Nat.min_eq_left s.fit.inside)

def PublicUdpSend.data (s : PublicUdpSend) : List U8 := s.payload.drop s.count.len.val

/-- The address of the send: the one the application named in the call or at bind, or the
one the host chose for it at the call when it named none (RFC 1122 4.1.3.5). -/
def PublicUdpSend.request (s : PublicUdpSend) : Udp.Host.SendRequest where
  srcPort := s.srcPort.val
  source := if (toAddress s.source).zero && !(s.check matches .Unspecified) then none else some (toAddress s.source)
  destination := toAddress s.to_.remote.address
  dstPort := s.to_.remote.port.val
  data := octs s.data
  options := octs s.options
  ttl := s.hop.map fun t => ⟨t.bv⟩
  dfMode := Udp.Host.udpDfMode s.df

theorem PublicUdpSend.octets (s : PublicUdpSend) :
    Udp.Host.optionOctets s.request ++ s.request.data = octs s.payload := s.fit.unit rfl rfl

/-- The packet an ordinary send stands for. -/
def PublicUdpSend.packet (s : PublicUdpSend) : Udp.Host.PendingSend :=
  ⟨s.request, some (toAddress s.source), s.slot.val, .ready, false⟩

/-- What native code did with a datagram from a named source. -/
inductive ExplicitUdpEvent where
  | enqueue (occ : ExplicitUdpOccurrence) (pos : Nat) (check : SourceCheck)
  /-- A native source check read it. -/
  | recheck (occ : ExplicitUdpOccurrence) (posBefore posAfter : Nat) (before after : SourceCheck)
  /-- `prepare` gave its SEND to IP, from the source it names. -/
  | select (occ : ExplicitUdpOccurrence)
  | emit (occ : ExplicitUdpOccurrence) (wire : List U8)
  /-- `pull` dropped it from the front of its row and answered why. -/
  | refuse (occ : ExplicitUdpOccurrence) (why : fictionet_interface_datagrams_with_ports.SendRefusal)
  /-- IP refused its SEND, and the report is owed. -/
  | unsent (occ : ExplicitUdpOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  | report (occ : ExplicitUdpOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  /-- A size change dropped it. -/
  | unfit (occ : ExplicitUdpOccurrence) (pos : Nat)

/-- What native code did with a datagram queued from 0.0.0.0. -/
inductive BootstrapUdpEvent where
  | enqueue (occ : BootstrapUdpOccurrence) (pos : Nat)
  /-- A new permission on its port ended its own. -/
  | revoke (occ : BootstrapUdpOccurrence) (pos : Nat)
  /-- `prepare` gave its SEND to IP, from 0.0.0.0. -/
  | select (occ : BootstrapUdpOccurrence)
  | emit (occ : BootstrapUdpOccurrence) (wire : List U8)
  | refuse (occ : BootstrapUdpOccurrence) (why : fictionet_interface_datagrams_with_ports.SendRefusal)
  | unsent (occ : BootstrapUdpOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  | report (occ : BootstrapUdpOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  | unfit (occ : BootstrapUdpOccurrence) (pos : Nat)

inductive PublicSourceEvent where
  /-- The events there were before, unchanged. -/
  | wildcard (event : ColdWildcardEvent)
  /-- A wildcard queued with its check already `.Held`. `source` is the interface
  source the host held then. The entry itself still names zero. -/
  | enqueueHeld (occ : ColdWildcardOccurrence) (pos : Nat) (source : addresses.Address)
  | named (event : ExplicitUdpEvent)
  /-- `pull` dropped the wildcard from index `pos` of its row and answered `why`
  in the same call. The answer is its one report: nothing is owed for it, and a
  lookup it waited for ends with it. The answer carries no size. -/
  | refuseWildcard (occ : ColdWildcardOccurrence) (pos : Nat)
      (why : fictionet_interface_datagrams_with_ports.SendRefusal)
  /-- IP or Link answered "later" to the SEND just selected, at this clock. The entry
  keeps its place. A lookup named in that answer is the `.waits` before it. -/
  | deferred (occ : PublicSourceOccurrence) (source : addresses.Address) (clock : Nat)
  | bootstrap (event : BootstrapUdpEvent)

/-- A datagram starts to wait for a lookup, hears that it failed, or leaves its queue for that. -/
inductive PublicSourceLookupEvent where
  | waits (occ : PublicSourceOccurrence) (source : addresses.Address) (hop : U128)
  | failed (occ : PublicSourceOccurrence) (hop : U128)
  | refused (occ : PublicSourceOccurrence) (hop : U128)

inductive PublicUdpEvent where
  | send (s : PublicUdpSend)
  | model (item : PublicUdpHistoryItem)
  | source (event : PublicSourceEvent)
  | lookup (event : PublicSourceLookupEvent)

abbrev PublicUdpLog := List PublicUdpEvent

def PublicUdpLog.sends (log : PublicUdpLog) : List PublicUdpSend :=
  log.filterMap fun | .send s => some s | _ => none

/-- What `publicUdpReading` reads, in order. -/
def PublicUdpLog.model (log : PublicUdpLog) : List PublicUdpHistoryItem :=
  log.filterMap fun | .model item => some item | _ => none

def PublicUdpLog.sources (log : PublicUdpLog) : List PublicSourceEvent :=
  log.filterMap fun | .source event => some event | _ => none

def PublicUdpLog.lookups (log : PublicUdpLog) : List PublicSourceLookupEvent :=
  log.filterMap fun | .lookup event => some event | _ => none

@[simp] theorem PublicUdpLog.model_append (a b : PublicUdpLog) :
    PublicUdpLog.model (a ++ b) = a.model ++ b.model := List.filterMap_append
@[simp] theorem PublicUdpLog.sends_append (a b : PublicUdpLog) :
    PublicUdpLog.sends (a ++ b) = a.sends ++ b.sends := List.filterMap_append
@[simp] theorem PublicUdpLog.sources_append (a b : PublicUdpLog) :
    PublicUdpLog.sources (a ++ b) = a.sources ++ b.sources := List.filterMap_append
@[simp] theorem PublicUdpLog.lookups_append (a b : PublicUdpLog) :
    PublicUdpLog.lookups (a ++ b) = a.lookups ++ b.lookups := List.filterMap_append

end StackGlue.Poll
