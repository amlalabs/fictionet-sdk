import RfcFormTcpCalls.Bridge

/-! # What a connection owes is a reset without text, and the segment it answers has the time of its call

`connRstOwe` logs a segment and the reset it is owed as one event at `t`. The segment has a time of its
own, and the form asks for no relation of the two, nor does it say that what is owed, for a segment or for an
ABORT, is a reset that carries no text. This TCP dates the segment at the call and owes such a reset: every
step keeps `OwedResets`. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type} {l es : List (CallsEv Message)} {e : CallsEv Message}

/-- What the event queues is a reset without text, and the segment it answers is dated at the call that took it. -/
def CallsEv.OwesReset : CallsEv Message → Prop
  | .connRstOwe t _ _ x _ tx _ => x.t = t ∧ tx.seg.header.flags.rst = true ∧ tx.seg.data = []
  | .abortOwe _ _ _ tx _ | .keepAliveAbortOwe _ _ _ tx _ => tx.seg.header.flags.rst = true ∧ tx.seg.data = []
  | _ => True

/-- Every event of the log queues only a reset without text (`CallsEv.OwesReset`). -/
def OwedResets (l : List (CallsEv Message)) : Prop := ∀ e ∈ l, e.OwesReset

theorem OwedResets.nil : OwedResets ([] : List (CallsEv Message)) := fun _ member => nomatch member

theorem OwedResets.append (before : OwedResets l) (added : OwedResets es) : OwedResets (l ++ es) :=
  fun e member => (List.mem_append.mp member).elim (before e) (added e)

theorem OwedResets.one {e : CallsEv Message} (owes : e.OwesReset) : OwedResets [e] :=
  List.forall_mem_singleton.mpr owes

theorem OwedResets.cons (first : OwedResets [e]) (rest : OwedResets es) : OwedResets (e :: es) :=
  first.append rest

/-- No event of `es` queues a reset for a segment, and one queued for an ABORT carries no text. -/
def NoConnRst (es : List (CallsEv Message)) : Bool :=
  es.all fun
    | .connRstOwe .. => false
    | .abortOwe _ _ _ tx _ | .keepAliveAbortOwe _ _ _ tx _ => tx.seg.header.flags.rst && tx.seg.data.isEmpty
    | _ => true

theorem OwedResets.of_none (none_ : NoConnRst es = true) : OwedResets es := fun e member => by
  have owes := List.all_eq_true.mp none_ e member
  cases e <;> first | trivial | cases owes | simpa [CallsEv.OwesReset] using owes

/-- Events that only carry host events queue nothing. -/
theorem OwedResets.of_hosts {Source : Type} (xs : List Source) (host : Source → HostForm.HostEv Message) :
    OwedResets (xs.map fun x => .host (host x)) := List.forall_mem_map.mpr fun _ _ => trivial

/-- Events that leave the queues of resets as they were queue none. -/
theorem OwedResets.of_unqueued {st : OwedState} (same : ∀ e ∈ es, owedStep st e = some st) : OwedResets es :=
  fun e member => by
    have kept := same e member
    cases e <;> first
      | trivial
      | exact (List.cons_ne_nil _ _ (List.append_right_eq_self.mp (congrArg (·.replies) (Option.some.inj kept)))).elim
      | exact (List.cons_ne_nil _ _ (List.append_right_eq_self.mp (congrArg (·.aborts) (Option.some.inj kept)))).elim

/-- An event with one entry on record queues no reset of a connection. -/
theorem OwedResets.of_one {e : CallsEv Message} {host : HostForm.HostEv Message} (one : toHostLog [e] = [host]) :
    OwedResets [e] := .one (by cases e <;> first | trivial | cases one)

/-- Events that no record shows queue no reset of a connection. -/
theorem OwedResets.of_unrecorded (none_ : toHostLog es = []) : OwedResets es := by
  intro e member
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  rw [toHostLog_append] at none_
  have here := (List.append_eq_nil_iff.mp none_).2
  cases e <;> trivial

/-- A log grown by concrete events, none a reset for a connection, keeps `OwedResets`. -/
macro "owed_resets_kept" : tactic =>
  `(tactic| first
    | exact id
    | (intro before
       repeat (first | exact before | refine OwedResets.append ?_ (.of_none (by rfl)))
       done))

end TcpProtoSpec.HostCalls
