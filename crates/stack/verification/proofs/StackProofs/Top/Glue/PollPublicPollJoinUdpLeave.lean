import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollPublicPollJoinUdpTags
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed

/-! # The ledger when a datagram leaves its row or waits, and when a report is handed up -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicSourceEntry.unsent_refused (e : PublicSourceEntry) (why : fictionet_interface_datagrams.SendRefusal) :
    (e.unsentEvent why).refusedBelow = some (e.occ, why) := by rcases e with _ | _ | _ <;> rfl

/-- What a source's place holds depends on its occurrence alone. -/
theorem PublicSourceEntry.holds_of_occ {e new : PublicSourceEntry} (occ : new.occ = e.occ) {send : PublicUdpSend}
    (held : (PublicUdpOrdinalPosition.source e).Holds send) : (PublicUdpOrdinalPosition.source new).Holds send := by
  change new.occ.Sends send; rw [occ]; exact held

theorem PublicUdpOrdinalEntry.mapSource_stays {f : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (f e).occ = e.occ) (entry : PublicUdpOrdinalEntry) : entry.Stays (entry.mapSource f) := by
  obtain ⟨accepted, acceptedPos, queued, owed⟩ := entry
  refine ⟨rfl, by cases queued <;> rfl, rfl, fun held place here => ?_⟩
  cases queued with
  | none => cases here
  | some old =>
    have was := held old rfl
    obtain rfl := Option.some.inj here
    cases old with
    | source e => exact PublicSourceEntry.holds_of_occ (keeps e) was
    | _ => exact was

/-- Behind the place of one that left every place moves up. -/
theorem PublicUdpOrdinalEntry.closeUp_stays (slot : Usize) (k : Nat) (entry : PublicUdpOrdinalEntry) :
    entry.Stays (entry.closeUp slot k) := by
  obtain ⟨accepted, acceptedPos, queued, owed⟩ := entry
  refine ⟨rfl, by cases queued <;> rfl, rfl, fun held place here => ?_⟩
  cases queued with
  | none => cases here
  | some old =>
    have was := held old rfl
    obtain rfl := Option.some.inj here
    cases old with
    | source e => exact PublicSourceEntry.holds_of_occ (PublicSourceEntry.onRow_occ (fun e => e.at_occ _) e) was
    | ordinary => exact was

/-- Each ordinary packet with `f` applied: its wait, not what was sent. -/
def PublicUdpOrdinalEntry.mapPacket (f : Udp.Host.PendingSend → Udp.Host.PendingSend)
    (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun
      | .ordinary slot pos packet => .ordinary slot pos (f packet)
      | other => other }

theorem PublicUdpOrdinalEntry.mapPacket_stays {f : Udp.Host.PendingSend → Udp.Host.PendingSend}
    (keeps : ∀ packet, (f packet).request = packet.request ∧ (f packet).reportedSource = packet.reportedSource)
    (entry : PublicUdpOrdinalEntry) : entry.Stays (entry.mapPacket f) := by
  obtain ⟨accepted, acceptedPos, queued, owed⟩ := entry
  refine ⟨rfl, by cases queued <;> rfl, rfl, fun held place here => ?_⟩
  cases queued with
  | none => cases here
  | some old =>
    have was := held old rfl
    obtain rfl := Option.some.inj here
    cases old with
    | ordinary slot pos packet =>
      obtain ⟨row, request, source⟩ := was
      exact ⟨row, (keeps packet).1.trans request, (keeps packet).2.trans source.1, source.2⟩
    | _ => exact was

theorem PublicUdpOrdinalEntry.mapPacket_source (f : Udp.Host.PendingSend → Udp.Host.PendingSend)
    (entry : PublicUdpOrdinalEntry) : (entry.mapPacket f).sourceEntry = entry.sourceEntry := by
  obtain ⟨_, _, _ | _ | _, _⟩ := entry <;> rfl

theorem PublicUdpOrdinalEntry.mapPacket_place (f : Udp.Host.PendingSend → Udp.Host.PendingSend)
    (entry : PublicUdpOrdinalEntry) (slot : Usize) : (entry.mapPacket f).place slot = entry.place slot := by
  obtain ⟨_, _, _ | _ | _, _⟩ := entry <;> rfl

/-- One ordinary packet waits for a lookup, in its place. -/
theorem PublicUdpOrdinalAlignment.packet_waits {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend} (aligned : PublicUdpOrdinalAlignment ledger history tagged) (hop : U128)
    (split : tagged = earlier ++ (slot, packet) :: later) (sources : after.entries = history.entries)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧ entry.sourceEntry = none ∧
      PublicUdpOrdinalAlignment (ledger.set id (entry.mapPacket (udpPacketWaiting · hop))) after
        (earlier ++ (slot, udpPacketWaiting packet hop) :: later) := by
  obtain ⟨before, entry, behind, rfl, pre, pick, post⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
  obtain ⟨sent, place, _ | _ | ⟨_, pos, _⟩, report⟩ := entry <;> cases pick
  refine ⟨before.length, ⟨sent, place, some (.ordinary slot pos packet), report⟩, by simp, rfl, ?_⟩
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sources, ← aligned.sources, List.filterMap_append, List.filterMap_append]; rfl
  · rw [List.filterMap_append, pre, ← post]; rfl
  · rw [owed, ← aligned.owed, List.filterMap_append, List.filterMap_append]; rfl
  · rw [sends, ← aligned.sends, List.map_append, List.map_append]; rfl

theorem PublicUdpOrdinalAlignment.packets {ledger : List PublicUdpOrdinalEntry} {history : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)} (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (f : Udp.Host.PendingSend → Udp.Host.PendingSend) :
    PublicUdpOrdinalAlignment (ledger.map (PublicUdpOrdinalEntry.mapPacket f)) history
      (ordinary.map fun x => (x.1, f x.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← aligned.sources, List.filterMap_map]
    refine List.filterMap_congr fun e _ => ?_
    obtain ⟨_, _, _ | ⟨_ | _ | _⟩, _⟩ := e <;> rfl
  · rw [← aligned.ordinary, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun e _ => ?_
    obtain ⟨_, _, _ | ⟨_ | _ | _⟩, _⟩ := e <;> rfl
  · rw [← aligned.owed, List.filterMap_map]; rfl
  · rw [← aligned.sends, List.map_map]; rfl

/-- What the alignment reads of a history. -/
theorem PublicUdpOrdinalAlignment.of_same {ledger : List PublicUdpOrdinalEntry} {a b : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)} (aligned : PublicUdpOrdinalAlignment ledger a ordinary)
    (entries : b.entries = a.entries) (refusal : b.refusal = a.refusal) (sends : b.log.sends = a.log.sends) :
    PublicUdpOrdinalAlignment ledger b ordinary :=
  ⟨aligned.sources.trans entries.symm, aligned.ordinary, by rw [refusal]; exact aligned.owed,
    by rw [sends]; exact aligned.sends⟩

theorem list_set_same {A : Type} {l : List A} {i : Nat} {x : A} (read : l[i]? = some x) : l.set i x = l := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.set_getElem_self inside

/-- `next` is the ledger after `id` left its queue: every other number stayed. -/
structure UdpLedgerLeft (accepted next : List PublicUdpOrdinalEntry) (id : Nat) (entry : PublicUdpOrdinalEntry) :
    Prop where
  at_ : accepted[id]? = some entry
  queued : entry.queued ≠ none
  length : next.length = accepted.length
  left : next[id]? = some { entry with queued := none }
  others : ∀ (j : Nat) old, j ≠ id → accepted[j]? = some old → ∃ new, next[j]? = some new ∧ old.Stays new
  ledgerKept : UdpLedgerKept accepted next

theorem UdpLedgerLeft.map {accepted next : List PublicUdpOrdinalEntry} {id : Nat} {entry : PublicUdpOrdinalEntry}
    (gone : UdpLedgerLeft accepted next id entry) (g : PublicSourceEntry → PublicSourceEntry)
    (keeps : ∀ e, (g e).occ = e.occ)
    (keepsBoot : KeepsBootstraps g) :
    UdpLedgerLeft accepted (next.map (PublicUdpOrdinalEntry.mapSource g)) id entry where
  at_ := gone.at_
  queued := gone.queued
  length := (List.length_map _).trans gone.length
  left := by rw [List.getElem?_map, gone.left]; rfl
  others j old ne read := by
    obtain ⟨new, here, stays⟩ := gone.others j old ne read
    exact ⟨_, by rw [List.getElem?_map, here]; rfl, stays.trans (new.mapSource_stays keeps)⟩
  ledgerKept := gone.ledgerKept.trans (.mapSource next keepsBoot)

/-- The report of the number that left is owed in its entry, or in the slot, or handed up. -/
theorem UdpLedgerLeft.move {accepted next : List PublicUdpOrdinalEntry} {id : Nat} {entry entry' :
    PublicUdpOrdinalEntry}
    {ended ends : List (Nat × UdpOutcome)} {owing : Option Nat} (gone : UdpLedgerLeft accepted next id entry)
    (ledger : UdpLedger accepted ended none) (move : UdpLedgerMove id entry none entry' ends owing) :
    UdpLedger (next.set id entry') (ended ++ ends) owing := by
  have inside := (List.getElem?_eq_some_iff.mp gone.left).1
  refine (ledger.move gone.at_ (ledger.fresh gone.at_ (.inl gone.queued)) move).related
    (by rw [List.length_set, List.length_set, gone.length]) fun j old read => ?_
  by_cases here : j = id
  · subst here
    rw [List.getElem?_set_self (gone.length ▸ inside)] at read
    obtain rfl := Option.some.inj read
    exact ⟨_, List.getElem?_set_self inside, .refl _⟩
  · rw [List.getElem?_set_ne (Ne.symm here)] at read
    rw [List.getElem?_set_ne (Ne.symm here)]
    exact gone.others j old here read

theorem UdpLedger.queued_free {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (ledger : UdpLedger accepted ended owing) {id : Nat} {entry : PublicUdpOrdinalEntry}
    (at_ : accepted[id]? = some entry) (queued : entry.queued ≠ none) : entry.reportOwed = none := by
  rcases ledger.stays id entry at_ with ⟨_, free⟩ | ⟨no, _⟩ | ⟨no, _⟩
  · exact free
  · exact (queued no).elim
  · exact (queued no).elim

/-- The number that left ended with `outcome`. -/
theorem UdpLedgerLeft.ended {accepted next : List PublicUdpOrdinalEntry} {id : Nat} {entry : PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} (gone : UdpLedgerLeft accepted next id entry) (ledger : UdpLedger accepted ended none)
    {outcome : UdpOutcome} (ends : outcome.Ends entry.accepted) : UdpLedger next (ended ++ [(id, outcome)]) none := by
  have moved := gone.move ledger (.ended none (.inl rfl) outcome ends)
  have free := ledger.queued_free gone.at_ gone.queued
  have left := gone.left
  obtain ⟨_, _, _, _⟩ := entry
  obtain rfl : _ = none := free
  rwa [list_set_same left] at moved

/-- Its report is owed in the native slot. -/
theorem UdpLedgerLeft.slot {accepted next : List PublicUdpOrdinalEntry} {id : Nat} {entry : PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} (gone : UdpLedgerLeft accepted next id entry)
    (ledger : UdpLedger accepted ended none) : UdpLedger next ended (some id) := by
  have moved := gone.move ledger (.slot (ledger.queued_free gone.at_ gone.queued))
  rwa [list_set_same gone.left, List.append_nil] at moved

/-- The number `id` left index `k` of the row `slot`. -/
private theorem UdpLedgerLeft.of_left {accepted : List PublicUdpOrdinalEntry} {id k : Nat} {slot : Usize}
    {entry : PublicUdpOrdinalEntry} (at_ : accepted[id]? = some entry) (queued : entry.queued ≠ none)
    (place : InQueueOrder accepted → entry.place slot = some k) :
    UdpLedgerLeft accepted (publicUdpLedgerLeft accepted slot k id entry) id entry where
  at_
  queued
  length := by simp [publicUdpLedgerLeft]
  left := List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at_).1)
  others j old ne read := ⟨_, (List.getElem?_set_ne ne.symm).trans ((List.getElem?_map ..).trans (congrArg _ read)),
    old.closeUp_stays slot k⟩
  ledgerKept := .left at_ place

/-- One of the history's entries leaves. -/
theorem PublicUdpOrdinalAlignment.source_leaves {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {e : PublicSourceEntry}
    (queued : e ∈ history.entries) (sources : after.entries = publicSourceLeft history.entries e.slot e.pos)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ id entry next, entry.queued = some (.source e) ∧ UdpLedgerLeft ledger next id entry ∧
      PublicUdpOrdinalAlignment next after ordinary := by
  obtain ⟨id, entry, at_, tracked, _⟩ := aligned.queued_source_id ordered queued
  have place := PublicUdpOrdinalEntry.queued_source tracked
  obtain ⟨before, behind, rfl, rfl⟩ := publicUdpLedger_split_at at_
  refine ⟨_, entry, _, place, .of_left at_ (by rw [place]; simp) fun _ => PublicUdpOrdinalEntry.place_source tracked,
    aligned.left e.slot e.pos ?_ ?_ owed sends⟩
  · have was := aligned.sources
    rw [List.filterMap_append, List.filterMap_cons_some tracked] at was
    rw [sources, ← was, publicSourceLeft_split (was ▸ ordered), List.filterMap_append]
  · rw [← aligned.ordinary, List.filterMap_append, List.filterMap_append, List.filterMap_cons_none]
    rw [PublicUdpOrdinalEntry.ordinaryEntry, place]; rfl

/-- An ordinary packet leaves. -/
theorem PublicUdpOrdinalAlignment.packet_leaves {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {k : Nat} {packet : Udp.Host.PendingSend} (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (split : tagged = earlier ++ (slot, packet) :: later) (plain : publicSourceAt history.entries slot k = false)
    (count : (pendingAtRow slot earlier).length = publicOrdinaryBefore history.entries slot k)
    (sources : after.entries = publicSourceLeft history.entries slot k)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ id entry next pos, entry.queued = some (.ordinary slot pos packet) ∧ UdpLedgerLeft ledger next id entry ∧
      PublicUdpOrdinalAlignment next after (earlier ++ later) := by
  obtain ⟨before, entry, behind, rfl, rfl, pick, rfl⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
  have picked : entry.ordinaryAt slot = some packet := by simp [PublicUdpOrdinalEntry.ordinaryAt, pick]
  obtain ⟨pos, place⟩ := PublicUdpOrdinalEntry.queued_packet picked
  refine ⟨before.length, entry, _, pos, place, .of_left (by simp) (by rw [place]; simp) fun order =>
    order.ordinary_place aligned rfl picked plain count, aligned.left slot k ?_ List.filterMap_append.symm owed sends⟩
  rw [sources, publicSourceLeft_ordinary plain, ← aligned.sources, List.filterMap_append, List.filterMap_append,
    List.filterMap_cons_none]
  rw [PublicUdpOrdinalEntry.sourceEntry, place]; rfl

/-- The report a wildcard or named source is owed is handed up. -/
theorem PublicUdpOrdinalAlignment.report_up {ledger : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary) (places : UdpLedger ledger ended owing)
    (slot : owing = none) {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) (entries : after.entries = history.entries)
    (free : after.refusal = none) (sends : after.log.sends = history.log.sends) :
    ∃ id entry next, ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      PublicUdpOrdinalAlignment next after ordinary ∧ UdpLedger next (ended ++ [(id, .reported why)]) none ∧
      UdpLedgerKept ledger next := by
  obtain ⟨id, entry, at_, is, unique⟩ := aligned.owed_id owed
  have notQueued : entry.queued = none := by
    rcases places.stays id entry at_ with ⟨_, no⟩ | ⟨none_, _⟩ | ⟨none_, _⟩
    · rw [is] at no; cases no
    · exact none_
    · exact none_
  let clear : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry := fun entry => { entry with reportOwed := none }
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨id, entry, ledger.map clear, at_, is, ⟨?_, ?_, ?_, ?_⟩,
    (places.move at_ (places.fresh at_ (.inr (by rw [is]; simp))) (.ended owing (.inl slot) (.reported why)
        trivial)).related
      (by rw [List.length_map, List.length_set]) fun j old read => ?_, .clearReportOwed ledger⟩
  · rw [entries, ← aligned.sources, List.filterMap_map]; rfl
  · rw [← aligned.ordinary, List.filterMap_map]; rfl
  · rw [free, List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  · rw [sends, ← aligned.sends, List.map_map]; rfl
  · by_cases here : j = id
    · subst here
      rw [List.getElem?_set_self inside] at read
      obtain rfl := Option.some.inj read
      refine ⟨_, by rw [List.getElem?_map, at_]; rfl, ?_⟩
      have same_ : clear entry = { entry with queued := none, reportOwed := none } := by
        obtain ⟨_, _, queued, _⟩ := entry
        obtain rfl : queued = none := notQueued
        rfl
      rw [same_]; exact .refl _
    · rw [List.getElem?_set_ne (Ne.symm here)] at read
      refine ⟨_, by rw [List.getElem?_map, read]; rfl, ?_⟩
      have none_ : old.reportOwed = none := by
        cases more : old.reportOwed with
        | none => rfl
        | some other => exact (here (unique j old other read more).symm).elim
      have same_ : clear old = old := by
        obtain ⟨_, _, _, owed⟩ := old
        obtain rfl : owed = none := none_
        rfl
      rw [same_]; exact .refl _

#print axioms UdpLedgerLeft.move
#print axioms PublicUdpOrdinalAlignment.source_leaves
#print axioms PublicUdpOrdinalAlignment.packet_leaves

end StackGlue.Poll
