import RfcFormTcpCalls.Bridge

/-! # What a connection owes for a segment is a reset, and the segment has the time of its call

`connRstOwe` logs a segment and the reset it is owed as one event at `t`. The segment has a time of its
own, and the form asks for no relation of the two, nor does it say that what is owed is a reset. This TCP dates
the segment at the call and owes a reset: every step keeps `OwedResets`. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type} {l es : List (CallsEv Message)}

/-- What is queued for a segment is a reset, and the segment is dated at the call that took it. -/
def OwedResets (l : List (CallsEv Message)) : Prop :=
  ∀ t nm pair x m tx more, .connRstOwe t nm pair x m tx more ∈ l →
    x.t = t ∧ tx.seg.header.flags.rst = true

theorem OwedResets.nil : OwedResets ([] : List (CallsEv Message)) :=
  fun _ _ _ _ _ _ _ member => nomatch member

theorem OwedResets.append (before : OwedResets l) (added : OwedResets es) :
    OwedResets (l ++ es) := fun t nm pair x m tx more member =>
  (List.mem_append.mp member).elim (before t nm pair x m tx more) (added t nm pair x m tx more)

theorem OwedResets.cons {e : CallsEv Message} (first : OwedResets [e]) (rest : OwedResets es) : OwedResets (e :: es) :=
  first.append rest

/-- The one event that owes a reset for a segment. -/
theorem OwedResets.connRst {t nm : Nat} {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (same : x.t = t)
    (reset : tx.seg.header.flags.rst = true) :
    OwedResets [(.connRstOwe t nm pair x m tx more : CallsEv Message)] :=
  fun _ _ _ _ _ _ _ member => by cases List.mem_singleton.mp member; exact ⟨same, reset⟩

/-- No event of `es` queues a reset for a segment. -/
def NoConnRst (es : List (CallsEv Message)) : Bool :=
  es.all fun | .connRstOwe .. => false | _ => true

theorem OwedResets.of_none (none_ : NoConnRst es = true) : OwedResets es :=
  fun _ _ _ _ _ _ _ member => nomatch List.all_eq_true.mp none_ _ member

/-- A finishing event takes nothing from below, so it queues no reset for a segment. -/
theorem OwedResets.of_below (none_ : ∀ e ∈ es, CallsEv.below e = []) : OwedResets es :=
  fun _ _ _ _ _ _ _ member => nomatch none_ _ member

/-- Events that only carry host events queue no reset for a segment. -/
theorem OwedResets.of_hosts {Source : Type} (xs : List Source) (host : Source → HostForm.HostEv Message) :
    OwedResets (xs.map fun x => .host (host x)) := fun _ _ _ _ _ _ _ member => by
  obtain ⟨_, _, same⟩ := List.mem_map.mp member
  cases same

/-- Events that leave the queue of resets as it was queue none. -/
theorem OwedResets.of_unqueued {st : OwedState} (same : ∀ e ∈ es, owedStep st e = some st) : OwedResets es :=
  fun _ _ _ _ _ _ _ member => by
    have grown := congrArg (·.replies) (Option.some.inj (same _ member))
    exact (List.cons_ne_nil _ _ (List.append_right_eq_self.mp grown)).elim

/-- An event with one entry on record queues no reset for a segment. -/
theorem OwedResets.of_one {e : CallsEv Message} {host : HostForm.HostEv Message} (one : toHostLog [e] = [host]) :
    OwedResets [e] := fun _ _ _ _ _ _ _ member => by
  cases List.mem_singleton.mp member
  cases one

/-- Events that no record shows queue no reset for a segment. -/
theorem OwedResets.of_unrecorded (none_ : toHostLog es = []) : OwedResets es := by
  intro t nm pair x m tx more member
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  rw [toHostLog_append] at none_
  cases (List.append_eq_nil_iff.mp none_).2

/-- A log grown by concrete events, none a reset for a segment, stays dated. -/
macro "owed_resets_kept" : tactic =>
  `(tactic| first
    | exact id
    | (intro before
       repeat (first | exact before | refine OwedResets.append ?_ (.of_none (by rfl)))
       done))

end TcpProtoSpec.HostCalls
