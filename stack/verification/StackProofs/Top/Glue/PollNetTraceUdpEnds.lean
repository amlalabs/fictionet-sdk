import StackProofs.Top.Glue.PollNetTraceUdpLedger
import StackProofs.Top.Glue.PollNetTraceCrossing

/-! # Each end of an accepted datagram is read off what UDP passed

UDP passes one thing for each datagram it is done with: the unit it wrote for IP, or the
report its `pull` handed up. `UdpEndsRead` puts the ends in the ledger next to those
items, one to one and in their order. So the item of an end is known by its place, also
when two datagrams are equal, and the reason and the octets are the ones in the item.

A report goes from UDP to the socket set, inside a poll. The socket set keeps the reason as
the last error of the row the report names, if that socket is still open, and `take_error`
gives it to the program. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- What UDP passed when it was done with a datagram. -/
inductive UdpFinish where
  /-- The SEND it made of IP, and the octets. -/
  | written (request : fictionet_interface_datagrams.IpSend U32 Unit) (wire : List U8)
  /-- IP's refusal, or a lookup that failed, handed up for the row `row`. -/
  | result (row : Usize) (why : fictionet_interface_datagrams.SendRefusal)
  /-- UDP's own refusal, handed up for the row `row`: the datagram was for `destination`. -/
  | refused (row : Usize) (why : fictionet_interface_datagrams_with_ports.SendRefusal)
      (destination : addresses.Address)

def udpReportFinish : Ab → Option UdpFinish
  | .IpResult (some row) (.Refused why) => some (.result row why)
  | .Unsent row why destination => some (.refused row why destination)
  | _ => none

/-- A report comes as a record when a poll pulls, and as an answer when the slow sync
does. -/
def PublicUdpHistoryItem.finish : PublicUdpHistoryItem → Option UdpFinish
  | .down (.unit request wire) => some (.written request wire)
  | .up (.record report) | .up (.answer (.inl (.inr (.Up report)))) => udpReportFinish report
  | _ => none

/-- `outcome` is the end of the accepted datagram `send` that the item `finish` shows. -/
inductive UdpOutcome.Shown (send : PublicUdpSend) : UdpOutcome → UdpFinish → Prop where
  /-- The unit went to the accepted destination. It went from the accepted source, unless
  that one was left to the interface. The request says that an address is being acquired exactly
  when the datagram was accepted under the permission, and then it went from 0.0.0.0. Its octets are a UDP datagram between the two
  addresses of that same unit, with the accepted ports and data. -/
  | sent {request : fictionet_interface_datagrams.IpSend U32 Unit} {wire : List U8} {addrs : Udp.IpAddrs}
      (destination : request.destination = send.to_.remote.address)
      (source : (toAddress send.source).zero = false → request.source = send.source)
      (permitted : request.initializing = true ↔ send.check = .Unspecified)
      (acquiring : request.initializing = true → request.source = bootstrapUdpZero ∧ send.source = bootstrapUdpZero)
      (ends : SameIp request.source request.destination addrs)
      (octets : Udp.Encodes { addrs := addrs }
        ⟨send.srcPort.val, send.to_.remote.port.val, octs send.data⟩ (octs wire)) :
      UdpOutcome.Shown send (.sent wire) (.written request wire)
  /-- The report was for the datagram's own row, with this reason. -/
  | reported (why : fictionet_interface_datagrams.SendRefusal) :
      UdpOutcome.Shown send (.reported why) (.result send.slot why)
  /-- The report was for the datagram's own row and destination, with this reason. -/
  | refused (why : fictionet_interface_datagrams_with_ports.SendRefusal) :
      UdpOutcome.Shown send (.refused why) (.refused send.slot why send.to_.remote.address)

/-- The ends are the finishing items of `crossed`, one to one and in order, each read for
the datagram accepted under that number. -/
def UdpEndsRead (accepted : List PublicUdpOrdinalEntry) (ended : List (Nat × UdpOutcome))
    (crossed : List PublicUdpHistoryItem) : Prop :=
  List.Forall₂ (fun e finish => ∃ entry, accepted[e.1]? = some entry ∧ e.2.Shown entry.accepted finish) ended
    (crossed.filterMap PublicUdpHistoryItem.finish)

theorem UdpOutcome.Shown.ends {send : PublicUdpSend} {outcome : UdpOutcome} {finish : UdpFinish}
    (shown : outcome.Shown send finish) : outcome.Ends send := by
  cases shown with
  | sent _ _ _ _ _ octets => exact ⟨_, octets⟩
  | _ => trivial

/-- What was written alone, as `UdpEndsWritten` has it. -/
theorem UdpEndsRead.written {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {crossed : List PublicUdpHistoryItem} (reads : UdpEndsRead accepted ended crossed) :
    UdpEndsWritten ended crossed := by
  let wire : UdpFinish → Option (List U8) := fun | .written _ wire => some wire | _ => none
  have report : ∀ r : Ab, (udpReportFinish r).bind wire = none := by
    intro r; unfold udpReportFinish; split <;> rfl
  have same_ : ended.filterMap (fun e => e.2.wire?) = (crossed.filterMap PublicUdpHistoryItem.finish).filterMap
      wire := by
    unfold UdpEndsRead at reads
    generalize crossed.filterMap PublicUdpHistoryItem.finish = finishes at reads ⊢
    induction reads with
    | nil => rfl
    | cons one _ ih =>
      obtain ⟨_, _, shown⟩ := one
      rw [List.filterMap_cons, List.filterMap_cons, ih]
      generalize (_ : Nat × UdpOutcome).2 = outcome at shown
      cases shown <;> rfl
  refine same_.trans ?_
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun item _ => ?_
  cases item with
  | down d => cases d <;> rfl
  | up item =>
    cases item with
    | record r => exact report r
    | never _ => rfl
    | answer a =>
      rcases a with (_ | pull) | _
      · rfl
      · cases pull with
        | Up r => exact report r
        | _ => rfl
      · rfl
  | _ => rfl

/-- The ends so far, when more datagrams were accepted or others moved. -/
theorem UdpEndsRead.kept {accepted next : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {crossed : List PublicUdpHistoryItem} (reads : UdpEndsRead accepted ended crossed) {more : List PublicUdpSend}
    (sends : next.map (·.accepted) = accepted.map (·.accepted) ++ more) : UdpEndsRead next ended crossed := by
  refine List.Forall₂.imp (fun e finish ⟨entry, read, shown⟩ => ?_) reads
  have here : (next.map (·.accepted))[e.1]? = some entry.accepted := by
    have inside := (List.getElem?_eq_some_iff.mp read).1
    rw [sends, List.getElem?_append_left (by simpa using inside), List.getElem?_map, read]; rfl
  rw [List.getElem?_map] at here
  obtain ⟨entry', read', same_⟩ := Option.map_eq_some_iff.mp here
  exact ⟨entry', read', same_ ▸ shown⟩

/-- One step more, with its own ends and its own items. -/
theorem UdpEndsRead.append {accepted : List PublicUdpOrdinalEntry} {ended more : List (Nat × UdpOutcome)}
    {crossed added : List PublicUdpHistoryItem} (first : UdpEndsRead accepted ended crossed)
    (next : UdpEndsRead accepted more added) : UdpEndsRead accepted (ended ++ more) (crossed ++ added) := by
  unfold UdpEndsRead at *
  rw [List.filterMap_append]
  exact List.rel_append first next

/-- The end at place `k` has its item, the `k`-th that finished a datagram. -/
theorem UdpEndsRead.at_ {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {crossed : List PublicUdpHistoryItem} (reads : UdpEndsRead accepted ended crossed) {k id : Nat}
    {outcome : UdpOutcome} (here : ended[k]? = some (id, outcome)) :
    ∃ entry finish, accepted[id]? = some entry ∧ (crossed.filterMap PublicUdpHistoryItem.finish)[k]? = some finish ∧
      outcome.Shown entry.accepted finish := by
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp here
  have inside' := List.Forall₂.length_eq reads ▸ inside
  obtain ⟨entry, read, shown⟩ := List.Forall₂.get reads inside inside'
  simp only [List.get_eq_getElem, is] at read shown
  exact ⟨entry, _, read, List.getElem?_eq_getElem inside', shown⟩

/-- An accepted datagram with no end is still there: queued, or its report is owed, in its
own entry or in the one native slot. However long no poll comes, it stays so. -/
theorem UdpLedger.open_ {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (ledger : UdpLedger accepted ended owing) {id : Nat} {entry : PublicUdpOrdinalEntry}
    (read : accepted[id]? = some entry) (none_ : id ∉ ended.map Prod.fst) :
    entry.queued.isSome ∨ entry.reportOwed.isSome ∨ owing = some id := by
  rcases ledger.stays id entry read with ⟨queued, _⟩ | ⟨_, owed⟩ | ⟨_, _, ⟨outcome, done⟩ | owes⟩
  · exact .inl queued
  · exact .inr (.inl owed)
  · exact (none_ (List.mem_map.mpr ⟨_, done, rfl⟩)).elim
  · exact .inr (.inr owes)

#print axioms UdpEndsRead.written
#print axioms UdpEndsRead.at_
#print axioms UdpLedger.open_

end StackGlue.Poll
