import RfcFormTcpCalls.SendsCover
import RfcFormTcpUniqAcks

/-! # A step goes one way

`OneWay es`: nothing arrives in `es`, or it sends nothing but resets. `HostOneWay` says it of what a
step adds to the host's log; `HostOneWay.record` reads it for one record's log. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type}

/-- Nothing arrives, or no segment goes but resets. -/
def OneWay (es : List Event) : Prop :=
  es.any (fun e => e.rx?.isSome) = false ∨ es.any plainSend = false

/-- The protocol events of an event of the host's log. -/
def hostEvents : HostEv Message → List Event
  | .conn _ x => proj (entries [x.ev])
  | _ => []

/-- `OneWay` for the events a step adds to the host's log. -/
def HostOneWay (evs : List (HostEv Message)) : Prop := OneWay (evs.flatMap hostEvents)

theorem OneWay.kind {es : List Event} (way : OneWay es) :
    (∀ e ∈ es, e.rx? = none) ∨ OnlyResets es := by
  rcases way with none_ | resets
  · refine .inl fun e member => ?_
    have := List.any_eq_false.mp none_ e member
    simpa using this
  · refine .inr fun t member => ?_
    have := List.any_eq_false.mp resets _ member
    simpa [plainSend] using this

theorem OneWay.of_subset {es fs : List Event} (way : OneWay fs) (inside : ∀ e ∈ es, e ∈ fs) :
    OneWay es := by
  rcases way with none_ | resets
  · exact .inl (List.any_eq_false.mpr fun e member => List.any_eq_false.mp none_ e (inside e member))
  · exact .inr (List.any_eq_false.mpr fun e member => List.any_eq_false.mp resets e (inside e member))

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
theorem HostOneWay.record {evs : List (HostEv Message)} (way : HostOneWay evs) (nm : Nat) :
    OneWay (proj (entries ((subLog nm evs).map Tagged.ev))) :=
  way.of_subset fun _ => record_events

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
