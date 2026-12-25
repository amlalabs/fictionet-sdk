import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

/-! # One step of the ledger of accepted datagrams -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Another number: it may have moved up its row or got another check. -/
structure PublicUdpOrdinalEntry.Stays (old new : PublicUdpOrdinalEntry) : Prop where
  accepted : new.accepted = old.accepted
  queued : new.queued.isSome = old.queued.isSome
  owed : new.reportOwed = old.reportOwed
  holds : (∀ place, old.queued = some place → place.Holds old.accepted) →
    ∀ place, new.queued = some place → place.Holds new.accepted

theorem PublicUdpOrdinalEntry.Stays.refl (entry : PublicUdpOrdinalEntry) : entry.Stays entry :=
  ⟨rfl, rfl, rfl, id⟩

theorem PublicUdpOrdinalEntry.Stays.trans {a b c : PublicUdpOrdinalEntry} (first : a.Stays b) (next : b.Stays c) :
    a.Stays c :=
  ⟨next.accepted.trans first.accepted, next.queued.trans first.queued, next.owed.trans first.owed,
    fun held => next.holds (first.holds held)⟩

/-- Every number keeps its place. -/
theorem UdpLedger.related {accepted next : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (ledger : UdpLedger accepted ended owing) (length : next.length = accepted.length)
    (stays : ∀ (id : Nat) old, accepted[id]? = some old → ∃ new, next[id]? = some new ∧ old.Stays new) :
    UdpLedger next ended owing := by
  have empty : ∀ {old new : PublicUdpOrdinalEntry}, old.Stays new → old.queued = none → new.queued = none :=
    fun same_ none_ => by
      have := same_.queued
      rw [none_] at this
      exact Option.not_isSome_iff_eq_none.mp (by rw [this]; simp)
  have back : ∀ (id : Nat) new, next[id]? = some new → ∃ old, accepted[id]? = some old ∧ old.Stays new := by
    intro id new read
    have inside : id < accepted.length := length ▸ (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨new', read', same_⟩ := stays id _ (List.getElem?_eq_getElem inside)
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨_, List.getElem?_eq_getElem inside, same_⟩
  refine ⟨ledger.once, fun id outcome done => ?_, fun id owes => ?_, fun id new read => ?_, fun new member => ?_,
    fun new member owed some_ => ?_⟩
  · obtain ⟨old, read, queued, owed, ends⟩ := ledger.ends id outcome done
    obtain ⟨new, read', same_⟩ := stays id old read
    exact ⟨new, read', empty same_ queued, same_.owed.trans owed, by rw [same_.accepted]; exact ends⟩
  · obtain ⟨fresh, old, read, queued, owed⟩ := ledger.owed id owes
    obtain ⟨new, read', same_⟩ := stays id old read
    exact ⟨fresh, new, read', empty same_ queued, same_.owed.trans owed⟩
  · obtain ⟨old, here, same_⟩ := back id new read
    rw [same_.queued, same_.owed]
    rcases ledger.stays id old here with queued | ⟨queued, owed⟩ | ⟨queued, owed⟩
    · exact .inl queued
    · exact .inr (.inl ⟨empty same_ queued, owed⟩)
    · exact .inr (.inr ⟨empty same_ queued, owed⟩)
  · obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨old, here, same_⟩ := back id new read
    exact same_.holds (ledger.holds old (List.mem_iff_getElem?.mpr ⟨id, here⟩))
  · obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨old, here, same_⟩ := back id new read
    rw [same_.accepted]
    exact ledger.reports old (List.mem_iff_getElem?.mpr ⟨id, here⟩) owed (same_.owed ▸ some_)

theorem UdpLedger.map {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (ledger : UdpLedger accepted ended owing) (f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry)
    (stays : ∀ entry : PublicUdpOrdinalEntry, entry.Stays (f entry)) : UdpLedger (accepted.map f) ended owing :=
  ledger.related (List.length_map _) fun _ old read => ⟨f old, by rw [List.getElem?_map, read]; rfl, stays old⟩

/-- Where a number goes that leaves its place: its report is owed in its own entry, or
in the native slot alone, or it ended. -/
inductive UdpLedgerMove (id : Nat) (entry : PublicUdpOrdinalEntry) :
    Option Nat → PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Option Nat → Prop
  | owes (occ : PublicSourceOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
      (sends : occ.Sends entry.accepted) :
      UdpLedgerMove id entry none { entry with queued := none, reportOwed := some (occ, why) } [] none
  | slot (none_ : entry.reportOwed = none) : UdpLedgerMove id entry none { entry with queued := none } [] (some id)
  | ended (owing : Option Nat) (here : owing = none ∨ owing = some id) (outcome : UdpOutcome)
      (ends : outcome.Ends entry.accepted) :
      UdpLedgerMove id entry owing { entry with queued := none, reportOwed := none } [(id, outcome)] none

theorem UdpLedger.move {accepted : List PublicUdpOrdinalEntry} {ended ends : List (Nat × UdpOutcome)}
    {owing owing' : Option Nat} (ledger : UdpLedger accepted ended owing) {id : Nat}
    {entry entry' : PublicUdpOrdinalEntry} (at_ : accepted[id]? = some entry) (fresh : id ∉ ended.map Prod.fst)
    (move : UdpLedgerMove id entry owing entry' ends owing') :
    UdpLedger (accepted.set id entry') (ended ++ ends) owing' := by
  have inside : id < accepted.length := (List.getElem?_eq_some_iff.mp at_).1
  have here : (accepted.set id entry')[id]? = some entry' := by rw [List.getElem?_set_self inside]
  have other : ∀ j, j ≠ id → (accepted.set id entry')[j]? = accepted[j]? := fun j ne =>
    List.getElem?_set_ne (Ne.symm ne)
  have same_ : entry'.accepted = entry.accepted ∧ entry'.queued = none := by cases move <;> exact ⟨rfl, rfl⟩
  have old : ∀ j outcome, (j, outcome) ∈ ended → j ≠ id := fun j outcome done eq =>
    fresh (List.mem_map.mpr ⟨(j, outcome), done, eq⟩)
  refine ⟨?_, fun j outcome done => ?_, fun j owes => ?_, fun j other_ read => ?_, fun x member => ?_,
    fun x member owed some_ => ?_⟩
  · cases move with
    | ended =>
      rw [List.map_append, List.nodup_append]
      exact ⟨ledger.once, by simp, fun a ha b hb eq => fresh (by
        obtain rfl := List.mem_singleton.mp hb; rwa [← eq])⟩
    | _ => rw [List.append_nil]; exact ledger.once
  · rcases List.mem_append.mp done with done | done
    · rw [other j (old j outcome done)]; exact ledger.ends j outcome done
    · cases move with
      | ended _ _ _ ends =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp done)
        exact ⟨_, here, rfl, rfl, ends⟩
      | _ => cases done
  · cases move with
    | slot none_ =>
      obtain rfl := Option.some.inj owes
      rw [List.append_nil]; exact ⟨fresh, _, here, rfl, none_⟩
    | _ => cases owes
  · by_cases eq : j = id
    · subst eq
      obtain rfl := Option.some.inj (here.symm.trans read)
      cases move with
      | owes => exact .inr (.inl ⟨rfl, rfl⟩)
      | slot none_ => exact .inr (.inr ⟨rfl, none_, .inr rfl⟩)
      | ended => exact .inr (.inr ⟨rfl, rfl, .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩⟩)
    · rw [other j eq] at read
      rcases ledger.stays j other_ read with a | a | ⟨a, b, ⟨outcome, done⟩ | owes⟩
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr ⟨a, b, .inl ⟨outcome, List.mem_append_left _ done⟩⟩)
      · cases move with
        | ended _ which => rcases which with no | no <;> rw [no] at owes <;> cases owes; exact (eq rfl).elim
        | _ => cases owes
  · rcases List.mem_or_eq_of_mem_set member with member | rfl
    · exact ledger.holds x member
    · intro place queued; rw [same_.2] at queued; cases queued
  · rcases List.mem_or_eq_of_mem_set member with member | rfl
    · exact ledger.reports x member owed some_
    · cases move with
      | owes occ why sends => obtain rfl := Option.some.inj some_; exact sends
      | slot none_ => rw [show entry.reportOwed = some owed from some_] at none_; cases none_
      | ended => cases some_

/-- A number that is queued, or owed its report, has not ended. -/
theorem UdpLedger.fresh {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (ledger : UdpLedger accepted ended owing) {id : Nat} {entry : PublicUdpOrdinalEntry}
    (at_ : accepted[id]? = some entry) (here : entry.queued ≠ none ∨ entry.reportOwed ≠ none) :
    id ∉ ended.map Prod.fst := by
  intro done
  obtain ⟨⟨_, outcome⟩, gone, rfl⟩ := List.mem_map.mp done
  obtain ⟨entry', read, queued, owed, _⟩ := ledger.ends _ outcome gone
  obtain rfl := Option.some.inj (at_.symm.trans read)
  rcases here with no | no
  · exact no queued
  · exact no owed

variable {p : PublicProfile}

theorem PublicUdpOrdinalEntry.queued_source {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (read : entry.sourceEntry = some e) : entry.queued = some (.source e) := by
  obtain ⟨place, queued, is⟩ := Option.bind_eq_some_iff.mp read
  cases place with
  | source => obtain rfl := Option.some.inj is; exact queued
  | _ => cases is

theorem PublicUdpOrdinalEntry.queued_packet {entry : PublicUdpOrdinalEntry} {slot : Usize}
    {packet : Udp.Host.PendingSend} (read : entry.ordinaryAt slot = some packet) :
    ∃ pos, entry.queued = some (.ordinary slot pos packet) := by
  obtain ⟨⟨i, x⟩, ordinary, here⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨place, queued, is⟩ := Option.bind_eq_some_iff.mp ordinary
  cases place with
  | ordinary i' pos x' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is)
    split at here
    · rename_i eq
      obtain rfl := Option.some.inj here
      exact ⟨pos, by rw [queued, show i' = slot from eq]⟩
    · cases here
  | _ => cases is

private theorem offered_of_layerEvent {item : UdpPullHistoryItem} {b : UdpLayerSim.Bl}
    (is : PublicUdpHistoryItem.layerEvent item = .offered b) : item = .offered b := by
  cases item with
  | above asked =>
    cases asked with
    | unit q _ => exact nomatch q
    | request q => exact nomatch q
    | _ => cases is
  | offered => cases is; rfl
  | _ => cases is

theorem PublicUdpCrossing.layer {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h) (items : List UdpPullHistoryItem) (taken : ∀ b, .offered b ∉ items) :
    PublicUdpCrossing old (log ++ publicLayerLog items) (h ++ items.map PublicUdpHistoryItem.layerEvent) := by
  induction items generalizing log h with
  | nil => simpa [publicLayerLog] using before
  | cons item rest ih =>
    simpa [publicLayerLog] using ih (before.model (.layerEvent item) fun b is =>
      taken b (offered_of_layerEvent is ▸ List.mem_cons_self)) fun b here => taken b (List.mem_cons_of_mem _ here)

theorem publicLayerLog_sends (items : List UdpPullHistoryItem) : (publicLayerLog items).sends = [] := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A native call that leaves every entry, every lookup, the report slot and the queues:
the ordinary run alone went on, by `events` and `items`. -/
theorem PublicUdpAt.items {m : PublicModel p} {u u' : Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} {next : PublicSourceHistory} {log : PublicUdpLog}
    {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)} {owing : Option Nat}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (events : List RetainedUdpEvent)
    (items : List UdpPullHistoryItem) (taken : ∀ b, .offered b ∉ items)
    (quiet : UdpEndsRead accepted [] (items.map PublicUdpHistoryItem.layerEvent))
    (slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows u' (next.ordinary ++ events) (next.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q'
      tagged next.entries next.lookups next.refusal)
    (noUdpCall : ∀ item ∈ items, ¬ UdpUserEvent (PublicUdpHistoryItem.layerEvent item)) :
    PublicUdpAt m u' (h ++ items.map PublicUdpHistoryItem.layerEvent)
      (next.next events (publicLayerLog items) next.entries next.refusal next.lookups) (log ++ publicLayerLog items)
      accepted ends owing q' tagged := by
  obtain ⟨model, looks⟩ := publicLayerLog_model items
  refine ⟨?_, ?_, ?_, at_.crossing.layer items taken, at_.ledger, ⟨?_, fun id owes => ?_⟩, ?_, ?_, ?_, ?_,
    at_.bootstraps, ?_⟩
  · obtain ⟨ordinary, run⟩ := at_.run
    exact ⟨ordinary ++ events, by change next.ordinary ++ _ = _; rw [run, List.append_assoc]⟩
  · change next.log ++ _ = _; rw [at_.logged, List.append_assoc]
  · rw [PublicUdpLog.sends_append, at_.quiet, publicLayerLog_sends]; rfl
  · rw [slot.1]; exact at_.owing.slot
  · rw [slot.2]; exact at_.owing.row id owes
  · simpa using at_.read.append quiet
  · change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ _))
    rw [PublicUdpLog.lookups_append, looks, List.append_nil]; exact at_.lookups
  · change PublicSourceState _ _ _ _ _ _ (PublicUdpLog.model (next.log ++ _)) _ _ _ _ _
    rw [PublicUdpLog.model_append, model]; exact state
  · refine ⟨at_.aligned.sources, at_.aligned.ordinary, at_.aligned.owed, ?_⟩
    change _ = PublicUdpLog.sends (next.log ++ _)
    rw [PublicUdpLog.sends_append, publicLayerLog_sends, List.append_nil]; exact at_.aligned.sends
  · rw [PublicUdpLog.model_append, model]
    exact List.forall_mem_append.mpr ⟨at_.noUdpCall, fun item hi => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact noUdpCall x hx⟩

#print axioms UdpLedger.move
#print axioms PublicUdpAt.items

end StackGlue.Poll
