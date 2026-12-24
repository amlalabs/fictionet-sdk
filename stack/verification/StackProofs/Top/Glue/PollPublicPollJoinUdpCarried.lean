import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryLater

/-! # The ledger of accepted datagrams through one UDP egress step

`UdpLedger.moved` is the frame: the place of each number may move, with the
datagram in it. `.left` takes one number off its queue: it is written, or its report is
owed, by its entry or by the one native slot. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem holds_of_occ {e e' : PublicSourceEntry} {send : PublicUdpSend} (same_ : e'.occ = e.occ)
    (holds : PublicUdpOrdinalPosition.Holds send (.source e)) : PublicUdpOrdinalPosition.Holds send (.source e') := by
  change e'.occ.Sends send; rw [same_]; exact holds

theorem PublicUdpOrdinalEntry.Stays.mapSource (entry : PublicUdpOrdinalEntry) {f : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (f e).occ = e.occ) : PublicUdpOrdinalEntry.Stays entry (entry.mapSource f) := by
  obtain ⟨accepted, pos, queued, owed⟩ := entry
  refine ⟨rfl, ?_, rfl, fun old place new => ?_⟩
  · cases queued <;> rfl
  · cases queued with
    | none => cases new
    | some at_ =>
      cases at_ with
      | source e => obtain rfl := Option.some.inj new; exact holds_of_occ (keeps e) (old _ rfl)
      | ordinary => obtain rfl := Option.some.inj new; exact old _ rfl

theorem PublicUdpOrdinalEntry.Stays.waitOrdinary (entry : PublicUdpOrdinalEntry) (hop : U64) :
    PublicUdpOrdinalEntry.Stays entry (entry.waitOrdinary hop) := by
  obtain ⟨accepted, pos, queued, owed⟩ := entry
  refine ⟨rfl, ?_, rfl, fun old place new => ?_⟩
  · cases queued <;> rfl
  · cases queued with
    | none => cases new
    | some at_ => cases at_ <;> (obtain rfl := Option.some.inj new; exact (old _ rfl :))

/-- The first entry of row `slot` left, and this number is not it. -/
theorem PublicUdpOrdinalEntry.Stays.headLeft {entry : PublicUdpOrdinalEntry} {slot : Usize}
    (behind : ∀ e, entry.sourceEntry = some e → ¬ (e.slot = slot ∧ e.pos = 0)) :
    PublicUdpOrdinalEntry.Stays entry (entry.sourceHeadLeft slot) := by
  obtain ⟨accepted, pos, queued, owed⟩ := entry
  cases queued with
  | none => exact ⟨rfl, rfl, rfl, fun _ _ new => by cases new⟩
  | some at_ =>
    cases at_ with
    | ordinary i k packet =>
      refine ⟨rfl, rfl, rfl, fun old place new => ?_⟩
      obtain rfl := Option.some.inj new; exact (old (.ordinary i k packet) rfl :)
    | source e =>
      have here : ¬ (e.settled.slot = slot ∧ e.settled.pos = 0) := by simpa using behind e rfl
      have moved : (PublicUdpOrdinalEntry.sourceHeadLeft slot ⟨accepted, pos, some (.source e), owed⟩).queued =
          some (.source (e.settled.onRow slot fun o => o.at_ (o.pos - 1))) := by
        change (if e.settled.slot = slot ∧ e.settled.pos = 0 then none
          else some (e.settled.onRow slot fun o => o.at_ (o.pos - 1))).map PublicUdpOrdinalPosition.source = _
        rw [ite_eq_right here]; rfl
      refine ⟨rfl, by rw [moved]; rfl, rfl, fun old place new => ?_⟩
      rw [moved] at new
      obtain rfl := Option.some.inj new
      refine holds_of_occ ?_ (old _ rfl)
      unfold PublicSourceEntry.onRow
      split <;> simp

variable {accepted next : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}

/-- Every number kept its datagram. -/
theorem UdpLedger.moved (old : UdpLedger accepted ended owing) (length : next.length = accepted.length)
    (keeps : ∀ (id : Nat) (entry entry' : PublicUdpOrdinalEntry), accepted[id]? = some entry →
      next[id]? = some entry' → PublicUdpOrdinalEntry.Stays entry entry') : UdpLedger next ended owing := by
  have fwd : ∀ {id : Nat} {entry : PublicUdpOrdinalEntry}, accepted[id]? = some entry → ∃ entry', next[id]? = some entry' := by
    intro id entry at_
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_, List.getElem?_eq_getElem (length ▸ inside)⟩
  have back : ∀ {id : Nat} {entry : PublicUdpOrdinalEntry}, next[id]? = some entry → ∃ old, accepted[id]? = some old := by
    intro id entry at_
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_, List.getElem?_eq_getElem (length ▸ inside)⟩
  have gone : ∀ {a b : PublicUdpOrdinalEntry}, PublicUdpOrdinalEntry.Stays a b → a.queued = none → b.queued = none :=
    fun {a b} k none_ => by have := k.queued; rw [none_] at this; simpa using this
  refine ⟨old.once, fun id outcome ended_ => ?_, fun id some_ => ?_, fun id entry' at' => ?_, fun entry' member place queued => ?_,
    fun entry' member owed some_ => ?_⟩
  · obtain ⟨entry, at_, queue, report, ends⟩ := old.ends id outcome ended_
    obtain ⟨entry', at'⟩ := fwd at_
    have k := keeps id entry entry' at_ at'
    exact ⟨entry', at', gone k queue, k.owed.trans report, by rw [k.accepted]; exact ends⟩
  · obtain ⟨fresh, entry, at_, queue, report⟩ := old.owed id some_
    obtain ⟨entry', at'⟩ := fwd at_
    have k := keeps id entry entry' at_ at'
    exact ⟨fresh, entry', at', gone k queue, k.owed.trans report⟩
  · obtain ⟨entry, at_⟩ := back at'
    have k := keeps id entry entry' at_ at'
    rw [k.owed, k.queued]
    rcases old.stays id entry at_ with h | ⟨q, h⟩ | ⟨q, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨gone k q, h⟩)
    · exact .inr (.inr ⟨gone k q, h⟩)
  · obtain ⟨id, at'⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨entry, at_⟩ := back at'
    have k := keeps id entry entry' at_ at'
    exact k.holds (old.holds entry (List.mem_of_getElem? at_)) place queued
  · obtain ⟨id, at'⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨entry, at_⟩ := back at'
    have k := keeps id entry entry' at_ at'
    rw [k.accepted]; exact old.reports entry (List.mem_of_getElem? at_) owed (k.owed ▸ some_)

/-- Where the number that left its queue is now. -/
inductive UdpLeft (entry : PublicUdpOrdinalEntry) (id : Nat) (owing : Option Nat) :
    PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Option Nat → Prop
  | ended {outcome : UdpOutcome} (ends : outcome.Ends entry.accepted) :
      UdpLeft entry id owing { entry with queued := none } [(id, outcome)] owing
  | owed (report : PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)
      (sends : report.1.Sends entry.accepted) :
      UdpLeft entry id owing { entry with queued := none, reportOwed := some report } [] owing
  | slot (free : owing = none) : UdpLeft entry id owing { entry with queued := none } [] (some id)

theorem UdpLedger.left (old : UdpLedger accepted ended owing) {id : Nat}
    {entry entry' : PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)} {owing' : Option Nat}
    (at_ : accepted[id]? = some entry) (queued : entry.queued.isSome = true) (at' : next[id]? = some entry')
    (left : UdpLeft entry id owing entry' ends owing') (length : next.length = accepted.length)
    (keeps : ∀ (j : Nat) (a b : PublicUdpOrdinalEntry), j ≠ id → accepted[j]? = some a → next[j]? = some b →
      PublicUdpOrdinalEntry.Stays a b) : UdpLedger next (ended ++ ends) owing' := by
  -- The number alone kept, and then changed.
  have notEnded : id ∉ ended.map Prod.fst := by
    intro h
    obtain ⟨⟨_, outcome⟩, member, rfl⟩ := List.mem_map.mp h
    obtain ⟨e, read, none_, _⟩ := old.ends _ outcome member
    obtain rfl := Option.some.inj (read.symm.trans at_)
    rw [none_] at queued; cases queued
  have notOwing : owing ≠ some id := by
    intro h
    obtain ⟨_, e, read, none_, _⟩ := old.owed id h
    obtain rfl := Option.some.inj (read.symm.trans at_)
    rw [none_] at queued; cases queued
  have noReport : entry.reportOwed = none := by
    rcases old.stays id entry at_ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    all_goals rw [h] at queued; cases queued
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have mid : UdpLedger (next.set id entry) ended owing := by
    refine old.moved (List.length_set.trans length) fun j a b readA readB => ?_
    by_cases here : j = id
    · subst here
      rw [List.getElem?_set_self (length ▸ inside)] at readB
      obtain rfl := Option.some.inj readB
      obtain rfl := Option.some.inj (readA.symm.trans at_)
      exact ⟨rfl, rfl, rfl, fun h => h⟩
    · rw [List.getElem?_set_ne (Ne.symm here)] at readB
      exact keeps j a b here readA readB
  have other : ∀ {j : Nat}, j ≠ id → (next.set id entry)[j]? = next[j]? := fun h => List.getElem?_set_ne (Ne.symm h)
  have gone : entry'.queued = none := by cases left <;> rfl
  have same_ : entry'.accepted = entry.accepted := by cases left <;> rfl
  have holds : UdpLedgerHolds next := by
    intro e member place read
    obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp member
    by_cases eq : j = id
    · subst eq
      obtain rfl := Option.some.inj (here.symm.trans at')
      rw [gone] at read; cases read
    · exact mid.holds e (List.mem_of_getElem? ((other eq).trans here)) place read
  have reports : UdpLedgerReports next := by
    intro e member owed read
    obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp member
    by_cases eq : j = id
    · subst eq
      obtain rfl := Option.some.inj (here.symm.trans at')
      cases left with
      | owed report sends => obtain rfl := Option.some.inj read; exact sends
      | ended | slot => rw [show entry.reportOwed = some owed from read] at noReport; cases noReport
    · exact mid.reports e (List.mem_of_getElem? ((other eq).trans here)) owed read
  have endsOf : ∀ j outcome, (j, outcome) ∈ ended → ∃ e, next[j]? = some e ∧ e.queued = none ∧
      e.reportOwed = none ∧ outcome.Ends e.accepted := by
    intro j outcome member
    obtain ⟨e, read, rest⟩ := mid.ends j outcome member
    have ne : j ≠ id := fun h => notEnded (h ▸ List.mem_map_of_mem (f := Prod.fst) member)
    exact ⟨e, (other ne).symm.trans read, rest⟩
  have owedOf : ∀ j, owing = some j → j ∉ ended.map Prod.fst ∧ j ≠ id ∧ ∃ e, next[j]? = some e ∧ e.queued = none ∧
      e.reportOwed = none := by
    intro j some_
    obtain ⟨fresh, e, read, rest⟩ := mid.owed j some_
    have ne : j ≠ id := fun h => notOwing (h ▸ some_)
    exact ⟨fresh, ne, e, (other ne).symm.trans read, rest⟩
  cases left with
  | @ended outcome ends =>
    refine ⟨?_, fun j o member => ?_, fun j some_ => ?_, fun j e read => ?_, holds, reports⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨old.once, by simp, fun a ha b hb eq => ?_⟩
      have here : b = id := by simpa using hb
      exact notEnded (here ▸ eq ▸ ha)
    · rcases List.mem_append.mp member with h | h
      · exact endsOf j o h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨_, at', rfl, noReport, ends⟩
    · obtain ⟨fresh, ne, rest⟩ := owedOf j some_
      refine ⟨?_, rest⟩
      rw [List.map_append, List.mem_append]
      rintro (h | h)
      · exact fresh h
      · exact ne (List.mem_singleton.mp h)
    · by_cases eq : j = id
      · subst eq
        obtain rfl := Option.some.inj (read.symm.trans at')
        exact .inr (.inr ⟨rfl, noReport, .inl ⟨outcome, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩⟩)
      · rcases mid.stays j e ((other eq).trans read) with h | h | ⟨a, b, ⟨o, h⟩ | h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨a, b, .inl ⟨o, List.mem_append_left _ h⟩⟩)
        · exact .inr (.inr ⟨a, b, .inr h⟩)
  | owed report _ =>
    rw [List.append_nil]
    refine ⟨old.once, endsOf, fun j some_ => ?_, fun j e read => ?_, holds, reports⟩
    · obtain ⟨fresh, _, rest⟩ := owedOf j some_; exact ⟨fresh, rest⟩
    · by_cases eq : j = id
      · subst eq
        obtain rfl := Option.some.inj (read.symm.trans at')
        exact .inr (.inl ⟨rfl, rfl⟩)
      · exact mid.stays j e ((other eq).trans read)
  | slot free =>
    rw [List.append_nil]
    refine ⟨old.once, endsOf, fun j some_ => ?_, fun j e read => ?_, holds, reports⟩
    · obtain rfl := Option.some.inj some_
      exact ⟨notEnded, _, at', rfl, noReport⟩
    · by_cases eq : j = id
      · subst eq
        obtain rfl := Option.some.inj (read.symm.trans at')
        exact .inr (.inr ⟨rfl, noReport, .inr rfl⟩)
      · rcases mid.stays j e ((other eq).trans read) with h | h | ⟨a, b, h | h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨a, b, .inl h⟩)
        · rw [free] at h; cases h

section Carried

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The UDP host `u` at the history `next`, with the ledger of accepted datagrams. -/
structure UdpCarried (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState) (next : PublicSourceHistory)
    (accepted : List PublicUdpOrdinalEntry) (ended : List (Nat × UdpOutcome)) (owing : Option Nat) : Prop where
  ledger : UdpLedger accepted ended owing
  owes : UdpOrdinaryOwing u accepted next.refusal owing
  logged : PublicSourceLookupsLogged next.entries next.lookups next.log.lookups
  state : ∃ q tagged, PublicSourceState mem c₀ facts₀ n u next.ordinary next.log.model q tagged next.entries
      next.lookups next.refusal ∧ PublicUdpOrdinalAlignment accepted next tagged

/-- From the history `next` UDP went on to the host `u`, and `items` passed, from any log that ends there. -/
def UdpGoesOn (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (next : PublicSourceHistory) (accepted₀ : List PublicUdpOrdinalEntry)
    (ended : List (Nat × UdpOutcome)) (u : UdpState)
    (items : List PublicUdpHistoryItem) : Prop :=
  ∃ (after : PublicSourceHistory) (ordinary : List RetainedUdpEvent) (log : PublicUdpLog)
    (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) (owing : Option Nat),
    after.ordinary = next.ordinary ++ ordinary ∧ after.log = next.log ++ log ∧ log.sends = [] ∧
    (∀ {old l crossed}, old ++ l.sends = next.log.sends → PublicUdpCrossing old l crossed →
      PublicUdpCrossing old (l ++ log) (crossed ++ items)) ∧
    UdpEndsRead accepted ends items ∧ UdpCarried mem c₀ facts₀ n u after accepted (ended ++ ends) owing ∧
    UdpBootstrapsKept accepted₀ accepted ∧ ∀ item ∈ log.model, ¬ UdpUserEvent item

end Carried

theorem UdpCarried.sends {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) :
    accepted.map (·.accepted) = next.log.sends := let ⟨_, _, _, aligned⟩ := carried.state; aligned.sends

/-- The ends since the step began, read for the datagrams the log accepted. Where they
are queued now does not matter. -/
def UdpSentRead (next : PublicSourceHistory) (ends : List (Nat × UdpOutcome)) (h : List PublicUdpHistoryItem) : Prop :=
  ∃ accepted : List PublicUdpOrdinalEntry, accepted.map (·.accepted) = next.log.sends ∧ UdpEndsRead accepted ends h

variable {p : PublicProfile} {m : PublicModel p}

/-- The carrier of one step, and what passed before it. -/
theorem PublicUdpOn.carried {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    (on : PublicUdpOn m u h) : ∃ (next : PublicSourceHistory) (log : PublicUdpLog)
      (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) (owing : Option Nat),
      (∃ ordinary, next.ordinary = m.udp.ordinary ++ ordinary) ∧ (next.log = m.udp.log ++ log ∧ log.sends = []) ∧
      PublicUdpCrossing m.udp.log.sends log h ∧ UdpSentRead next ends h ∧
      UdpBootstrapsKept m.accepted accepted ∧ (∀ item ∈ log.model, ¬ UdpUserEvent item) ∧
      UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.base.udpRows u next
        accepted (m.ended ++ ends) owing :=
  let ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  ⟨next, log, accepted, ends, owing, at_.run, ⟨at_.logged, at_.quiet⟩, at_.crossing, ⟨accepted, at_.aligned.sends, at_.read⟩,
    at_.bootstraps, at_.noUdpCall,
    ⟨at_.ledger, at_.owing, at_.lookups, q, tagged, at_.state, at_.aligned⟩⟩

theorem UdpCarried.on {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.base.udpRows u
      next accepted (m.ended ++ ends) owing) (run : ∃ ordinary, next.ordinary = m.udp.ordinary ++ ordinary)
    (logged : next.log = m.udp.log ++ log ∧ log.sends = []) (crossing : PublicUdpCrossing m.udp.log.sends log h)
    (written : UdpSentRead next ends h) (bootstraps : UdpBootstrapsKept m.accepted accepted)
    (noUdpCall : ∀ item ∈ log.model, ¬ UdpUserEvent item) :
    PublicUdpOn m u h :=
  let ⟨q, tagged, state, aligned⟩ := carried.state
  let ⟨_, sends, reads⟩ := written
  ⟨next, log, accepted, ends, owing, q, tagged,
    ⟨run, logged.1, logged.2, crossing, carried.ledger, carried.owes,
      reads.kept (more := []) (by rw [aligned.sends, sends, List.append_nil]), carried.logged, state, aligned,
      bootstraps, noUdpCall⟩⟩

theorem UdpGoesOn.on {u' : Udp p.UM p.U p.P p.Rows p.Addr} {h items : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted₀ : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)}
    (step : UdpGoesOn p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts m.base.udpRows next
      accepted₀ (m.ended ++ ends) u' items) (run : ∃ ordinary, next.ordinary = m.udp.ordinary ++ ordinary)
    (logged : next.log = m.udp.log ++ log ∧ log.sends = []) (crossing : PublicUdpCrossing m.udp.log.sends log h)
    (written : UdpSentRead next ends h) (bootstraps : UdpBootstrapsKept m.accepted accepted₀)
    (noUdpCall : ∀ item ∈ log.model, ¬ UdpUserEvent item) :
    PublicUdpOn m u' (h ++ items) := by
  obtain ⟨after, ordinary', log', accepted, ends', owing, run', logged', quiet, crosses, written', carried,
    boot', noUdpCall'⟩ := step
  obtain ⟨ordinary, run⟩ := run
  obtain ⟨_, sends, reads⟩ := written
  refine UdpCarried.on (ends := ends ++ ends') (List.append_assoc .. ▸ carried)
    ⟨ordinary ++ ordinary', by rw [run', run, List.append_assoc]⟩ ⟨by rw [logged', logged.1, List.append_assoc], by
      rw [PublicUdpLog.sends_append, logged.2, quiet]; rfl⟩
    (crosses (by rw [logged.1, PublicUdpLog.sends_append]) crossing)
    ⟨accepted, UdpCarried.sends carried, (reads.kept (more := log'.sends) (by
      rw [UdpCarried.sends carried, sends, logged', PublicUdpLog.sends_append])).append written'⟩
    (bootstraps.trans boot') (by
      rw [PublicUdpLog.model_append]
      exact List.forall_mem_append.mpr ⟨noUdpCall, noUdpCall'⟩)

end StackGlue.Poll
