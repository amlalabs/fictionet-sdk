import RfcFormTcpCalls.Bridge

/-! # The segment a queued reset answers has the time of its call

`connRstOwe` logs a segment and the reset it is owed as one event at `t`. The segment has a time of its
own, and the form asks for no relation of the two. This TCP dates the segment at the call: every step
keeps `ArrivalsDated`. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type} {l es : List (CallsEv Message)}

/-- The segment that a queued reset answers is dated at the call that took it. -/
def ArrivalsDated (l : List (CallsEv Message)) : Prop :=
  ∀ t nm pair x m tx more, .connRstOwe t nm pair x m tx more ∈ l → x.t = t

theorem ArrivalsDated.nil : ArrivalsDated ([] : List (CallsEv Message)) :=
  fun _ _ _ _ _ _ _ member => nomatch member

theorem ArrivalsDated.append (before : ArrivalsDated l) (added : ArrivalsDated es) :
    ArrivalsDated (l ++ es) := fun t nm pair x m tx more member =>
  (List.mem_append.mp member).elim (before t nm pair x m tx more) (added t nm pair x m tx more)

/-- The one event that owes a reset for a segment. -/
theorem ArrivalsDated.connRst {t nm : Nat} {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (same : x.t = t) :
    ArrivalsDated [(.connRstOwe t nm pair x m tx more : CallsEv Message)] :=
  fun _ _ _ _ _ _ _ member => by cases List.mem_singleton.mp member; exact same

/-- No event of `es` queues a reset for a segment. -/
def NoConnRst (es : List (CallsEv Message)) : Bool :=
  es.all fun | .connRstOwe .. => false | _ => true

theorem ArrivalsDated.of_none (none_ : NoConnRst es = true) : ArrivalsDated es :=
  fun _ _ _ _ _ _ _ member => nomatch List.all_eq_true.mp none_ _ member

/-- A finishing event takes nothing from below, so it queues no reset for a segment. -/
theorem ArrivalsDated.of_below (none_ : ∀ e ∈ es, CallsEv.below e = []) : ArrivalsDated es :=
  fun _ _ _ _ _ _ _ member => nomatch none_ _ member

/-- Events that only carry host events queue no reset for a segment. -/
theorem ArrivalsDated.of_hosts {Source : Type} (xs : List Source) (host : Source → HostForm.HostEv Message) :
    ArrivalsDated (xs.map fun x => .host (host x)) := fun _ _ _ _ _ _ _ member => by
  obtain ⟨_, _, same⟩ := List.mem_map.mp member
  cases same

/-- Events of one time, in the calls and in the records, date the segments they answer. -/
theorem ArrivalsDated.of_times {now : Nat} (calls : ∀ e ∈ es, e.time = some now)
    (records : ∀ e ∈ toHostLog es, ∀ t, e.time = some t → t = now) : ArrivalsDated es := by
  intro t nm pair x m tx more member
  have called : t = now := Option.some.inj (calls _ member)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  refine (records (.conn nm ⟨some pair, none, .entry (.received x m)⟩) ?_ x.t rfl).trans called.symm
  rw [toHostLog_append]
  exact List.mem_append_right _ List.mem_cons_self

/-- Events that no record shows queue no reset for a segment. -/
theorem ArrivalsDated.of_unrecorded (none_ : toHostLog es = []) : ArrivalsDated es := by
  intro t nm pair x m tx more member
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  rw [toHostLog_append] at none_
  cases (List.append_eq_nil_iff.mp none_).2

/-- A log grown by concrete events, none a reset for a segment, stays dated. -/
macro "arrivals_kept" : tactic =>
  `(tactic| first
    | exact id
    | (intro before
       repeat (first | exact before | refine ArrivalsDated.append ?_ (.of_none (by rfl)))
       done))

end TcpProtoSpec.HostCalls
