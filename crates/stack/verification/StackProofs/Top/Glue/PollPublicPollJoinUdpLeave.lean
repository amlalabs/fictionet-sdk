import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollPublicPollJoinUdpTags
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalEntryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOwed

/-! # The ledger when the first datagram of a row leaves, and when a report is handed up -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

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

/-- Behind the first entry of a row every place moves up. -/
theorem PublicUdpOrdinalEntry.headLeft_stays {slot : Usize} {entry : PublicUdpOrdinalEntry}
    (behind : ∀ e, entry.sourceEntry = some e → ¬ (e.slot = slot ∧ e.pos = 0)) :
    entry.Stays (entry.sourceHeadLeft slot) := by
  obtain ⟨accepted, acceptedPos, queued, owed⟩ := entry
  cases queued with
  | none => exact ⟨rfl, rfl, rfl, fun _ _ no => nomatch no⟩
  | some old =>
    cases old with
    | ordinary i pos packet =>
      exact ⟨rfl, rfl, rfl, fun held place here => by
        obtain rfl := Option.some.inj here; exact held (.ordinary i pos packet) rfl⟩
    | source e =>
      have later : ¬ (e.settled.slot = slot ∧ e.settled.pos = 0) := by
        rw [e.settled_slot, e.settled_pos]; exact behind e rfl
      have moved : (⟨accepted, acceptedPos, some (.source e), owed⟩ : PublicUdpOrdinalEntry).sourceHeadLeft slot =
          ⟨accepted, acceptedPos, some (.source (e.settled.onRow slot fun o => o.at_ (o.pos - 1))), owed⟩ := by
        suffices here : (if e.settled.slot = slot ∧ e.settled.pos = 0 then none
            else some (e.settled.onRow slot fun o => o.at_ (o.pos - 1))).map PublicUdpOrdinalPosition.source =
              some (.source (e.settled.onRow slot fun o => o.at_ (o.pos - 1))) by
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, Option.bind_some]
          congr
        rw [ite_eq_right later]; rfl
      rw [moved]
      refine ⟨rfl, rfl, rfl, fun held place here => ?_⟩
      have was := held _ rfl
      obtain rfl := Option.some.inj here
      have occ : (e.settled.onRow slot fun o => o.at_ (o.pos - 1)).occ = e.occ := by
        unfold PublicSourceEntry.onRow; split
        · rw [PublicSourceEntry.at_occ, e.settled_occ]
        · exact e.settled_occ
      exact PublicSourceEntry.holds_of_occ occ was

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

/-- The wildcard or named source first on its row leaves. -/
theorem PublicUdpOrdinalAlignment.source_leaves {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {e : PublicSourceEntry}
    (queued : e ∈ history.entries) (head : e.pos = 0)
    (sources : after.entries = publicSourceLeft (history.entries.map (·.settled)) e.slot)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ id entry next, entry.queued = some (.source e) ∧ UdpLedgerLeft ledger next id entry ∧
      PublicUdpOrdinalAlignment next after ordinary := by
  obtain ⟨id, entry, at_, tracked, unique⟩ := aligned.queued_source_id ordered queued
  obtain ⟨next, length, get⟩ := aligned.source_head_left e.slot sources owed sends
  have place := PublicUdpOrdinalEntry.queued_source tracked
  refine ⟨id, entry, _, place, ⟨at_, by rw [place]; simp, length, ?_, fun j old ne read => ?_,
    ?_⟩, next⟩
  rotate_left 2
  · exact .of_head_left length (by rw [get, at_, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared tracked head])
      (fun j _ => get j) at_ fun _ => head ▸ PublicUdpOrdinalEntry.place_source tracked
  · rw [get, at_, Option.map_some, PublicUdpOrdinalEntry.source_head_cleared tracked head]
  · exact ⟨_, by rw [get, read]; rfl, old.headLeft_stays fun e' is at0 =>
      ne (unique j old e' read is at0.1 (at0.2.trans head.symm)).symm⟩

/-- The ordinary packet first on its row leaves. -/
theorem PublicUdpOrdinalAlignment.packet_leaves {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend} (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (front : publicSourceAt history.entries slot 0 = false)
    (split : tagged = earlier ++ (slot, packet) :: later) (first : pendingAtRow slot earlier = [])
    (sources : after.entries = publicSourceLeft (history.entries.map (·.settled)) slot)
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ id entry next pos, entry.queued = some (.ordinary slot pos packet) ∧ UdpLedgerLeft ledger next id entry ∧
      PublicUdpOrdinalAlignment next after (earlier ++ later) := by
  obtain ⟨id, entry, next, at_, tracked, prior, after', left, length, get⟩ :=
    aligned.ordinary_head_left split first sources owed sends
  obtain ⟨pos, place⟩ := PublicUdpOrdinalEntry.queued_packet tracked
  refine ⟨id, entry, next, pos, place, ⟨at_, by rw [place]; simp, length, left, fun j old ne read => ?_,
    .of_head_left length left get at_ fun order => order.first_ordinary aligned front at_ tracked prior⟩, after'⟩
  refine ⟨_, by rw [get j ne, read]; rfl, old.headLeft_stays fun e is at0 => ?_⟩
  have queued : e ∈ history.entries := by
    rw [← aligned.sources]
    exact List.mem_filterMap.mpr ⟨old, List.mem_iff_getElem?.mpr ⟨j, read⟩, is⟩
  exact Bool.false_ne_true (front.symm.trans (publicSourceAt_iff.mpr ⟨e, queued, at0.1, at0.2⟩))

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

theorem publicSourceLeft_map_settled (entries : List PublicSourceEntry) (i : Usize) :
    (publicSourceLeft entries i).map (·.settled) = publicSourceLeft (entries.map (·.settled)) i := by
  rw [publicSourceLeft_eq, publicSourceLeft_eq]
  unfold publicSourceAfterDrops
  rw [List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  simp only [Function.comp_apply, e.settled_pos, e.settled_slot]
  split
  · rfl
  · cases e with
    | named _ | bootstrap _ => rfl
    | wildcard t => obtain ⟨_, _, _ | _ | _⟩ := t <;> rfl

theorem list_set_same {A : Type} {l : List A} {i : Nat} {x : A} (read : l[i]? = some x) : l.set i x = l := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.set_getElem_self inside

#print axioms UdpLedgerLeft.move
#print axioms PublicUdpOrdinalAlignment.source_leaves
#print axioms PublicUdpOrdinalAlignment.packet_leaves

end StackGlue.Poll
