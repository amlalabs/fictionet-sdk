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
UDP datagram with its ports. -/
def UdpOutcome.Ends (accepted : PublicUdpSend) : UdpOutcome → Prop
  | .reported _ | .refused _ => True
  | .sent wire => ∃ addrs : Udp.IpAddrs, Udp.Encodes { addrs := addrs }
      ⟨accepted.srcPort.val, accepted.to_.remote.port.val, octs accepted.data⟩ (octs wire)

/-- The place holds the datagram that was accepted. -/
def PublicUdpOrdinalPosition.Holds (send : PublicUdpSend) : PublicUdpOrdinalPosition → Prop
  | .source (.wildcard t) => t.occ.Sends send
  | .source (.named t) => t.occ.Sends send
  | .ordinary slot _ packet => slot = send.slot ∧ packet.request = send.request ∧
      packet.reportedSource = some (toAddress send.source)
  | .bootstrap slot _ => slot = send.slot

/-- Each number's place holds the datagram accepted with it. -/
def UdpLedgerHolds (accepted : List PublicUdpOrdinalEntry) : Prop :=
  ∀ entry ∈ accepted, ∀ place, entry.queued = some place → place.Holds entry.accepted

/-- The occurrence is the accepted datagram. -/
def PublicSourceOccurrence.Sends (send : PublicUdpSend) : PublicSourceOccurrence → Prop
  | .wildcard occ => occ.Sends send
  | .named occ => occ.Sends send

/-- A report owed in an entry is for the datagram accepted under that number. -/
def UdpLedgerReports (accepted : List PublicUdpOrdinalEntry) : Prop :=
  ∀ entry ∈ accepted, ∀ owed, entry.reportOwed = some owed → owed.1.Sends entry.accepted

def UdpOutcome.wire? : UdpOutcome → Option (List U8)
  | .sent wire => some wire
  | .reported _ | .refused _ => none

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
