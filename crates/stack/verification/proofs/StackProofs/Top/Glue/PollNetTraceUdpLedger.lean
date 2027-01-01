import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistorySendStep

/-! # Where each accepted datagram is, with the native report slot

A datagram is queued, owed a report, or ended. Native code has one slot for a report it
still has to hand up, and an ordinary datagram's report is there and in no entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The datagram `accepted` ended with `outcome`: what was written is its octets in a
UDP datagram with its ports, behind its IP options. -/
def UdpOutcome.Ends (accepted : PublicUdpSend) : UdpOutcome → Prop
  | .reported _ | .refused => True
  | .sent wire => ∃ addrs : Udp.IpAddrs, Udp.Encodes { addrs, options := octs accepted.options }
      ⟨accepted.srcPort.val, accepted.to_.remote.port.val, octs accepted.data⟩
      (octs (wire.drop accepted.count.len.val))

/-- The datagram `occ` from 0.0.0.0 is this send. -/
structure BootstrapUdpOccurrence.Sends (occ : BootstrapUdpOccurrence) (s : PublicUdpSend) : Prop where
  slot : occ.slot = s.slot
  source : bootstrapUdpZero = s.source
  remote : .V4 occ.remote = s.to_.remote.address
  srcPort : occ.srcPort = s.srcPort
  dstPort : occ.dstPort = s.to_.remote.port
  hop : occ.hop = s.hop
  df : occ.df = s.df
  payload : occ.payload = s.payload
  options : occ.options = s.count
  check : s.check = .Unspecified

/-- The occurrence is the accepted datagram. -/
def PublicSourceOccurrence.Sends (send : PublicUdpSend) : PublicSourceOccurrence → Prop
  | .wildcard occ => occ.Sends send
  | .named occ => occ.Sends send
  | .bootstrap occ => occ.Sends send

theorem PublicSourceOccurrence.Sends.slot {occ : PublicSourceOccurrence} {send : PublicUdpSend} (sends : occ.Sends send) :
    occ.slot = send.slot := by
  cases occ with
  | wildcard occ => exact (show occ.Sends send from sends).slot
  | named occ => exact (show occ.Sends send from sends).slot
  | bootstrap occ => exact (show occ.Sends send from sends).slot

theorem PublicSourceOccurrence.Sends.remote {occ : PublicSourceOccurrence} {send : PublicUdpSend}
    (sends : occ.Sends send) : occ.remote = send.to_.remote.address := by
  cases occ with
  | wildcard occ => exact (show occ.Sends send from sends).remote
  | named occ => exact (show occ.Sends send from sends).remote
  | bootstrap occ => exact (show occ.Sends send from sends).remote

/-- Its ports and octets are the accepted ones. -/
theorem PublicSourceOccurrence.Sends.datagram {occ : PublicSourceOccurrence} {send : PublicUdpSend}
    (sends : occ.Sends send) : occ.srcPort = send.srcPort ∧ occ.dstPort = send.to_.remote.port ∧
      occ.payload = send.payload ∧ occ.options = send.count := by
  cases occ with
  | wildcard occ =>
    have sends : occ.Sends send := sends
    exact ⟨sends.srcPort, sends.dstPort, sends.payload, sends.options⟩
  | named occ =>
    have sends : occ.Sends send := sends
    exact ⟨sends.srcPort, sends.dstPort, sends.payload, sends.options⟩
  | bootstrap occ =>
    have sends : occ.Sends send := sends
    exact ⟨sends.srcPort, sends.dstPort, sends.payload, sends.options⟩

/-- Its hop limit and DF mode are the accepted ones. -/
theorem PublicSourceOccurrence.Sends.options {occ : PublicSourceOccurrence} {send : PublicUdpSend}
    (sends : occ.Sends send) : occ.hop = send.hop ∧ occ.df = send.df := by
  cases occ with
  | wildcard occ => exact ⟨(show occ.Sends send from sends).hop, (show occ.Sends send from sends).df⟩
  | named occ => exact ⟨(show occ.Sends send from sends).hop, (show occ.Sends send from sends).df⟩
  | bootstrap occ => exact ⟨(show occ.Sends send from sends).hop, (show occ.Sends send from sends).df⟩

/-- The request IP gets is for an address acquisition exactly for a datagram accepted under the
permission to send from 0.0.0.0. -/
theorem PublicSourceOccurrence.Sends.permitted {occ : PublicSourceOccurrence} {send : PublicUdpSend}
    (sends : occ.Sends send) : occ.initializing = true ↔ send.check = .Unspecified := by
  cases occ with
  | wildcard occ => exact ⟨fun no => (nomatch no), fun is_ => ((show occ.Sends send from sends).check is_).elim⟩
  | named occ => exact ⟨fun no => (nomatch no), fun is_ => ((show occ.Sends send from sends).check is_).elim⟩
  | bootstrap occ => exact ⟨fun _ => (show occ.Sends send from sends).check, fun _ => rfl⟩

/-- The place holds the datagram that was accepted. -/
def PublicUdpOrdinalPosition.Holds (send : PublicUdpSend) : PublicUdpOrdinalPosition → Prop
  | .source e => e.occ.Sends send
  | .ordinary slot _ packet => slot = send.slot ∧ packet.request = send.request ∧
      packet.reportedSource = some (toAddress send.source) ∧ send.check = .Held ∧ (toAddress send.source).zero = false

theorem PublicUdpOrdinalPosition.Holds.slot {send : PublicUdpSend} {place : PublicUdpOrdinalPosition}
    (holds : place.Holds send) : place.slot = send.slot := by
  cases place with
  | source => exact PublicSourceOccurrence.Sends.slot holds
  | ordinary => exact holds.1

/-- Each number's place holds the datagram accepted with it. -/
def UdpLedgerHolds (accepted : List PublicUdpOrdinalEntry) : Prop :=
  ∀ entry ∈ accepted, ∀ place, entry.queued = some place → place.Holds entry.accepted

/-- A report owed in an entry is for the datagram accepted under that number. -/
def UdpLedgerReports (accepted : List PublicUdpOrdinalEntry) : Prop :=
  ∀ entry ∈ accepted, ∀ owed, entry.reportOwed = some owed → owed.1.Sends entry.accepted

def UdpOutcome.wire? : UdpOutcome → Option (List U8)
  | .sent wire => some wire
  | .reported _ | .refused => none

/-- The datagrams that ended as sent are the units UDP gave IP, in order. -/
def UdpEndsWritten (ends : List (Nat × UdpOutcome)) (crossed : List PublicUdpHistoryItem) : Prop :=
  ends.filterMap (fun e => e.2.wire?) = crossed.filterMap fun | .down (.unit _ wire) => some wire | _ => none

/-- Each accepted datagram is at one place: queued, owed a report, or ended. `owing` is
the ordinary datagram whose report the native slot holds. -/
structure UdpLedger (accepted : List PublicUdpOrdinalEntry) (ended : List (Nat × UdpOutcome))
    (owing : Option Nat) : Prop where
  once : (ended.map Prod.fst).Nodup
  ends : ∀ id outcome, (id, outcome) ∈ ended → ∃ entry, accepted[id]? = some entry ∧
    entry.queued = none ∧ entry.reportOwed = none ∧ outcome.Ends entry.accepted
  owed : ∀ id, owing = some id → id ∉ ended.map Prod.fst ∧ ∃ entry, accepted[id]? = some entry ∧
    entry.queued = none ∧ entry.reportOwed = none
  stays : ∀ (id : Nat) entry, accepted[id]? = some entry →
    (entry.queued.isSome = true ∧ entry.reportOwed = none ∨ entry.queued = none ∧ entry.reportOwed.isSome = true ∨
      entry.queued = none ∧ entry.reportOwed = none ∧ ((∃ outcome, (id, outcome) ∈ ended) ∨ owing = some id))
  holds : UdpLedgerHolds accepted
  reports : UdpLedgerReports accepted

/-- The slot holds an ordinary datagram's report exactly when it is occupied and no
wildcard or named source owns it. The row native code noted is that datagram's. -/
structure UdpOrdinaryOwing {UM U P Rows Addr : Type} (u : Udp UM U P Rows Addr)
    (accepted : List PublicUdpOrdinalEntry)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (owing : Option Nat) : Prop where
  slot : owing.isSome = (u.send_error.isSome && refusal.isNone)
  row : ∀ id, owing = some id → ∃ entry, accepted[id]? = some entry ∧ u.send_error_at = entry.accepted.slot

/-- The slot and its row as they were. -/
theorem UdpOrdinaryOwing.kept {UM U P Rows Addr : Type} {u next : Udp UM U P Rows Addr}
    {accepted : List PublicUdpOrdinalEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {owing : Option Nat}
    (owes : UdpOrdinaryOwing u accepted refusal owing)
    (slot : next.send_error = u.send_error ∧ next.send_error_at = u.send_error_at) :
    UdpOrdinaryOwing next accepted refusal owing :=
  ⟨by rw [slot.1]; exact owes.slot, by rw [slot.2]; exact owes.row⟩

#print axioms UdpOrdinaryOwing.kept

end StackGlue.Poll
