import RfcFormTcpCalls.OwedResets
import RfcFormTcpCalls.SendsCover
import RfcFormTcpUniqAcks
import TcpLayer.Inv.TopInv.FirstValues

/-! # A step goes one way

`OneWay p es`: nothing arrives in `es`, or it sends nothing but resets and, after a log `p` with no SYN of
the peer processed, processes none. `HostOneWay` says it of what a step adds to the host's log;
`HostOneWay.record` reads it for one record's log. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type}

/-- Nothing arrives, or no segment goes but resets and the peer's first SYN is not among what is processed. -/
def OneWay (p es : List Event) : Prop :=
  es.any (fun e => e.rx?.isSome) = false ∨
    (es.any plainSend = false ∧ (peerSyn p = none → es.any takesSyn = false))

/-- The protocol events of an event of the host's log. -/
def hostEvents : HostEv Message → List Event
  | .conn _ x => proj (entries [x.ev])
  | _ => []

/-- `OneWay` for the events a step adds to the host's log. -/
def HostOneWay (p : List Event) (evs : List (HostEv Message)) : Prop := OneWay p (evs.flatMap hostEvents)

theorem OneWay.kind {p es : List Event} (way : OneWay p es) :
    (∀ e ∈ es, e.rx? = none) ∨ OnlyResets es := by
  rcases way with none_ | ⟨resets, _⟩
  · refine .inl fun e member => ?_
    have := List.any_eq_false.mp none_ e member
    simpa using this
  · refine .inr fun t member => ?_
    have := List.any_eq_false.mp resets _ member
    simpa [plainSend] using this

theorem OneWay.of_subset {p es fs : List Event} (way : OneWay p fs) (inside : ∀ e ∈ es, e ∈ fs) :
    OneWay p es := by
  have fewer {f : Event → Bool} (all : fs.any f = false) : es.any f = false :=
    List.any_eq_false.mpr fun e member => List.any_eq_false.mp all e (inside e member)
  exact way.imp fewer fun ⟨resets, first⟩ => ⟨fewer resets, fun none_ => fewer (first none_)⟩

/-- A log that grows one way keeps the values of the peer's first SYN. -/
theorem OneWay.takesFirst {a : Agreed} {p es : List Event} (way : OneWay p es) (old : TakesFirst a p) :
    TakesFirst a (p ++ es) := by
  rcases way with none_ | ⟨_, first⟩
  · exact old.sends none_
  · exact old.grow fun none_ => (peerSyn_still (first none_)).trans none_

/-- An arrival that is not processed, or that follows the peer's first SYN. -/
theorem OneWay.of_arrival {p more : List Event} {x : Rx}
    (passed : x.d.action ≠ .process ∨ (peerSyn p).isSome = true)
    (resets : more.any plainSend = false := by rfl) (sends : more.any takesSyn = false := by rfl) :
    OneWay p (.received x :: more) := by
  refine .inr ⟨by rw [List.any_cons, resets]; rfl, fun none_ => ?_⟩
  rw [List.any_cons, sends, Bool.or_false]
  rcases passed with other | seen
  · change (x.seg.isSyn && x.d.action == .process) = false
    rw [beq_false_of_ne other, Bool.and_false]
  · rw [none_] at seen; cases seen

/-- What the step adds to one record's log is among what it adds to the host's. -/
theorem record_events {evs : List (HostEv Message)} {nm : Nat} {e : Event}
    (member : e ∈ proj (entries ((subLog nm evs).map Tagged.ev))) : e ∈ evs.flatMap hostEvents := by
  induction evs with
  | nil => cases member
  | cons h t ih =>
    rw [List.flatMap_cons, List.mem_append]
    cases h with
    | conn n x =>
      by_cases same : n = nm
      · have split : (subLog nm (.conn n x :: t)).map Tagged.ev =
            [x.ev] ++ (subLog nm t).map Tagged.ev := by simp [subLog, same]
        rw [split, Uniq.entries_append, Uniq.proj_append, List.mem_append] at member
        exact member.imp id ih
      · have skip : subLog nm (.conn n x :: t) = subLog nm t := by simp [subLog, same]
        rw [skip] at member
        exact .inr (ih member)
    | _ => exact .inr (ih (by simpa [subLog] using member))

/-- What the step adds to one record's log goes one way when the step does. -/
theorem HostOneWay.record {p : List Event} {evs : List (HostEv Message)} (way : HostOneWay p evs) (nm : Nat) :
    OneWay p (proj (entries ((subLog nm evs).map Tagged.ev))) :=
  way.of_subset fun _ => record_events

/-- A step that goes one way at one time owes a segment nothing but a reset. -/
theorem HostOneWay.owedResets {p : List Event} {es : List (CallsEv Message)} {now : Nat}
    (way : HostOneWay p (toHostLog es)) (calls : ∀ e ∈ es, e.time = some now)
    (records : ∀ e ∈ toHostLog es, ∀ t, e.time = some t → t = now) : OwedResets es := by
  intro t nm pair x m tx more member
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  rw [toHostLog_append] at way records
  have entry {e : Event} {y : Tagged Message} (inside : .conn nm y ∈ toHostLog [.connRstOwe t nm pair x m tx more])
      (is : e ∈ hostEvents (.conn nm y)) :
      e ∈ (toHostLog before ++ toHostLog (.connRstOwe t nm pair x m tx more :: after)).flatMap hostEvents :=
    List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (List.mem_append_left (toHostLog after) inside), is⟩
  have received := entry (e := .received x) (.head _) (List.mem_singleton_self _)
  have sent := entry (e := .sent tx) (.tail _ (.head _)) (List.mem_singleton_self _)
  exact ⟨(records _ (List.mem_append_right _ List.mem_cons_self) x.t rfl).trans (Option.some.inj (calls _ member)).symm,
    (OneWay.kind way).resolve_left (fun none_ => nomatch none_ _ received) _ sent⟩

/-- A step that sends nothing but resets adds no other segment to a record's log. -/
theorem quiet_record {evs : List (HostEv Message)} (quiet : (evs.flatMap hostEvents).any plainSend = false)
    (nm : Nat) : (proj (entries ((subLog nm evs).map Tagged.ev))).any plainSend = false :=
  List.any_eq_false.mpr fun e member => List.any_eq_false.mp quiet e (record_events member)

/-- What events of one record add to its log. -/
theorem hostEvents_conns (nm : Nat) (xs : List (Tagged Message)) :
    (xs.map (HostEv.conn nm)).flatMap hostEvents = proj (entries (xs.map Tagged.ev)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.map_cons, List.flatMap_cons, ih, show (x :: rest).map Tagged.ev =
      [x.ev] ++ rest.map Tagged.ev from rfl, Uniq.entries_append, Uniq.proj_append]
    rfl

end TcpLayerTopInv
