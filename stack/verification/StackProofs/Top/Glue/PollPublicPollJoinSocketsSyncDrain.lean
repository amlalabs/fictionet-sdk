import StackProofs.Top.Glue.PollPublicPollJoinSocketsSyncDrop
import StackProofs.Top.Glue.PollPublicPollJoinParts

/-! # The numbers while the slow sync hands up reports

`UdpSyncPoint` is UDP between two pulls of the sync, with every report handed up
whatever the native slot holds: each datagram taken off a row has ended. So the ledger
owes nothing in between. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

structure UdpSyncPoint (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s4 : U32) (s6 : U128) (ad : Addr) (sends : List PublicUdpSend) (u : UdpState) (l : List RetainedUdpEvent)
    (h : List PublicUdpHistoryItem) (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups) (accepted : List PublicUdpOrdinalEntry)
    (ended : List (Nat × UdpOutcome)) : Prop where
  state : PublicSourceDraining mem c₀ facts₀ n s4 s6 ad u l h q tagged entries lookups
  named : accepted.filterMap PublicUdpOrdinalEntry.sourceEntry = entries
  plain : accepted.filterMap PublicUdpOrdinalEntry.ordinaryEntry = tagged
  owed : accepted.filterMap (·.reportOwed) = []
  sent : accepted.map (·.accepted) = sends
  ledger : UdpLedger accepted ended none

/-- How its number ends, at the pull that hands its report up. -/
def PublicSourceDrop.outcome (d : PublicSourceDrop) : UdpOutcome :=
  match d.cause with
  | .lookup _ => .reported .AddressUnreachable6
  | .size _ _ => .refused .DoesNotFit

theorem PublicSourceDrop.shown {d : PublicSourceDrop} {send : PublicUdpSend} (row : d.slot = send.slot) :
    d.outcome.Shown send d.finish := by
  obtain ⟨_, _, _, _, cause⟩ := d
  cases cause with
  | lookup =>
    obtain rfl := row
    exact .reported _
  | size => exact .refused _

/-- The place is in the row the datagram was accepted on. -/
theorem PublicUdpOrdinalPosition.Holds.slot {send : PublicUdpSend} {place : PublicUdpOrdinalPosition}
    (holds : place.Holds send) : place.slot = send.slot := by
  cases place with
  | source e =>
    cases e with
    | wildcard t => exact (show t.occ.Sends send from holds).slot
    | named t => exact (show t.occ.Sends send from holds).slot
  | ordinary => exact holds.1
  | bootstrap => exact holds

/-- What the datagrams that ended in the sync show: one report for each, in order, read
for the send its number was accepted with. Nothing went to IP. -/
structure UdpSyncShown (sends : List PublicUdpSend) (log : PublicUdpLog) (ends : List (Nat × UdpOutcome))
    (items : List PublicUdpHistoryItem) : Prop where
  crossing : PublicUdpCrossing log items
  above : ∀ e ∈ items, EvAboveOnly e
  quiet : log.sends = []
  read : ∀ accepted : List PublicUdpOrdinalEntry, accepted.map (·.accepted) = sends → UdpEndsRead accepted ends items

theorem UdpSyncShown.nil {sends : List PublicUdpSend} : UdpSyncShown sends [] [] [] :=
  ⟨.nil, (fun _ no => nomatch no), rfl, fun _ _ => .nil⟩

theorem UdpSyncShown.append {sends : List PublicUdpSend} {a b : PublicUdpLog} {x y : List (Nat × UdpOutcome)}
    {i j : List PublicUdpHistoryItem} (first : UdpSyncShown sends a x i) (next : UdpSyncShown sends b y j) :
    UdpSyncShown sends (a ++ b) (x ++ y) (i ++ j) :=
  ⟨first.crossing.append next.crossing, fun e here => (List.mem_append.mp here).elim (first.above e) (next.above e),
    by rw [PublicUdpLog.sends_append, first.quiet, next.quiet]; rfl,
    fun accepted same_ => (first.read accepted same_).append (next.read accepted same_)⟩

/-- One end beside its one report. -/
theorem UdpSyncShown.one {accepted : List PublicUdpOrdinalEntry} {id : Nat} {entry : PublicUdpOrdinalEntry}
    (read : accepted[id]? = some entry) {outcome : UdpOutcome} {finish : UdpFinish}
    (shown : outcome.Shown entry.accepted finish) {items : List PublicUdpHistoryItem}
    (item : items.filterMap PublicUdpHistoryItem.finish = [finish]) (next : List PublicUdpOrdinalEntry)
    (same_ : next.map (·.accepted) = accepted.map (·.accepted)) : UdpEndsRead next [(id, outcome)] items := by
  refine UdpEndsRead.kept (accepted := accepted) (more := []) ?_ (by rw [same_, List.append_nil])
  unfold UdpEndsRead
  rw [item]
  exact .cons ⟨entry, read, shown⟩ .nil

variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s4 : U32}
  {s6 : U128} {ad : Addr} {sends : List PublicUdpSend} {u u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
  {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
  {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
  {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}

/-- The native slot is no part of the point. -/
theorem UdpSyncPoint.slot (at_ : UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends u l h q tagged entries lookups accepted ended)
    (err : Option fictionet_interface_datagrams.SendRefusal) :
    UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends { u with send_error := err } l h q tagged entries lookups accepted
      ended := { at_ with state := at_.state.slot err }

/-- One scan. The datagram it took, if any, has ended. -/
theorem UdpSyncPoint.scanned (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {gone : Usize → Nat} {sized : Prop}
    {first : List PublicSourceDrop}
    (at_ : UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends u l h q tagged entries lookups accepted ended)
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    ∃ es q' tagged' accepted' ends items,
      UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends u' (l ++ es) (h ++ (PublicUdpLog.model (first.flatMap (·.log)))) q'
        tagged' entries' lookups' accepted' (ended ++ ends) ∧ q'.live = q.live ∧
      UdpSyncShown sends (first.flatMap (·.log)) ends items := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ =>
    subst same_
    exact ⟨[], q, tagged, accepted, [], [], by simpa [PublicUdpLog.model] using at_, rfl, .nil⟩
  | took d _ drop limits frame =>
    obtain ⟨es, q', tagged', next, live, front⟩ :=
      at_.state.drop_tags sendFacts drop (fun a b eq => (limits a b eq).2) frame
    obtain ⟨items, crossing, above, quiet, finish⟩ := drop.crossing
    obtain ⟨id, entry, place, read, queued, row, left⟩ :=
      publicUdpNumbers_leave at_.named at_.plain at_.state.body.ordered front
    have holds := at_.ledger.holds entry (List.mem_of_getElem? read) place queued
    let gone : PublicUdpOrdinalEntry := { entry with queued := none, reportOwed := none }
    obtain ⟨named, plain⟩ := left gone rfl
    have moved := at_.ledger.move read (at_.ledger.fresh read (.inl (by rw [queued]; simp)))
      (.ended none (.inl rfl) d.outcome (by unfold PublicSourceDrop.outcome; split <;> trivial))
    refine ⟨es, q', tagged', publicUdpNumbersLeft d.slot id gone accepted, [(id, d.outcome)], items,
      ⟨by simpa using next, named, plain, publicUdpNumbersLeft_owed d.slot at_.owed rfl,
        (publicUdpNumbersLeft_sends (gone := gone) d.slot read rfl).trans at_.sent, moved.map _ (·.up_stays d.slot)⟩, live,
      ⟨by simpa using crossing, above, by simpa using quiet,
        fun next same_ => UdpSyncShown.one read (PublicSourceDrop.shown (row.symm.trans holds.slot)) finish next (same_.trans at_.sent.symm)⟩⟩

/-- Pulls until the slot is empty. -/
theorem UdpSyncPoint.drained (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {now : U64} {gone : Usize → Nat}
    {drops : List PublicSourceDrop} {last : UdpState}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops last entries' lookups')
    (at_ : UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends u l h q tagged entries lookups accepted ended) :
    ∃ es q' tagged' accepted' ends items,
      UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends last (l ++ es) (h ++ (PublicUdpLog.model (drops.flatMap (·.log)))) q'
        tagged' entries' lookups' accepted' (ended ++ ends) ∧ q'.live = q.live ∧
      UdpSyncShown sends (drops.flatMap (·.log)) ends items := by
  induction drain generalizing l h q tagged accepted ended with
  | done => exact ⟨[], q, tagged, accepted, [], [], by simpa [PublicUdpLog.model] using at_, rfl, .nil⟩
  | pull _ _ scan _ ih =>
    obtain ⟨es₁, q₁, _, _, ends₁, items₁, mid, live₁, shown₁⟩ := (at_.slot none).scanned sendFacts scan
    obtain ⟨es₂, q₂, tagged₂, accepted₂, ends₂, items₂, done, live₂, shown₂⟩ := ih mid
    refine ⟨es₁ ++ es₂, q₂, tagged₂, accepted₂, ends₁ ++ ends₂, items₁ ++ items₂, ?_, live₂.trans live₁, ?_⟩
    · rw [List.flatMap_append, PublicUdpLog.model_append]
      simpa only [List.append_assoc] using done
    · rw [List.flatMap_append]; exact shown₁.append shown₂

/-- With the slot empty and no failed lookup left, the point is a state of the table. -/
theorem UdpSyncPoint.settled
    (at_ : UdpSyncPoint mem c₀ facts₀ n s4 s6 ad sends u l h q tagged entries lookups accepted ended)
    (free : u.send_error = none) (clean : NoFailedLookupBelow mem u.rows n.val) :
    PublicSourceState mem c₀ facts₀ n { u with source4 := s4, source6 := s6, addresses := ad } l h q tagged entries
      lookups none := by
  have sound := at_.state.sound clean
  refine ⟨at_.state.base.run, at_.state.base.kept, .inl free, ?_, fun _ => sound.1, fun _ => sound.2, at_.state.checks⟩
  have body := at_.state.body
  rw [← free] at body
  exact body

#print axioms UdpSyncPoint.settled
#print axioms UdpSyncPoint.drained

end StackGlue.Poll
