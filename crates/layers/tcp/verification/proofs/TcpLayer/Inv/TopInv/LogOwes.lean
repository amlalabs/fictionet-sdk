import RfcFormTcpCalls.OwedResets
import TcpLayer.Inv.TopInv.EachAt
import TcpLayer.Top.Form.OwedAtOpening

/-! # What the log queues

Every reset that the log owes carries no text (`OwedResets`). A connection opens, and a SYN,ACK with a cookie is queued, with
no reset of an ABORT owed for its pair (`AnswersLast`): those resets went to the queue before it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type} {l es : List (CallsEv Message)}

/-- The event opens a connection, or queues a SYN,ACK with a cookie, or resets a segment that the connection processed. -/
def answers : CallsEv Message → Bool
  | .cookieOwe .. => true
  | .connRstOwe _ _ _ x .. => x.d.action == .process
  | .host (.conn nm x) => opens nm (.host (.conn nm x))
  | _ => false

/-- The event is of the connection of `pair`, whose local address an active OPEN gives. -/
def NamesPair (pair : Lookup.Pair Address) (x : Tagged Message) : Prop :=
  TagOk pair x ∧ ∀ t here b route, x.ev = .entry (.user t (.openActive (some here) b route)) → here = pair.localSocket.address

/-- No reset of an ABORT is owed for the pair. -/
def NoneOwed (log : List (CallsEv Message)) (pair : Lookup.Pair Address) : Prop :=
  ∀ {owed}, owedState log = some owed → ∀ abort ∈ owed.aborts, abort.2.pair ≠ pair

theorem NoneOwed.quiet {pair : Lookup.Pair Address} {e : CallsEv Message} (before : NoneOwed l pair)
    (same : ∀ state, owedStep state e = some state) : NoneOwed (l ++ [e]) pair := by
  intro owed state
  rw [owedState_append] at state
  obtain ⟨old, was, now⟩ := Option.bind_eq_some_iff.mp state
  refine before (was.trans ?_)
  simpa [owedFrom, same] using now

/-- A connection opens, and a SYN,ACK with a cookie is queued, with no reset of an ABORT owed for its pair. A segment that is
owed a reset opens none. -/
def AnswersLast (done : List (CallsEv Message)) : CallsEv Message → Prop
  | .cookieOwe _ a .. => NoneOwed done a.pair
  | .connRstOwe _ _ _ x .. => x.d.action ≠ .process
  | .host (.conn nm x) => opens nm (.host (.conn nm x)) = true → ∀ {pair}, NamesPair pair x → NoneOwed done pair
  | _ => True

/-- No event of `es` answers a pair. -/
def AnswersNone (es : List (CallsEv Message)) : Bool := es.all fun e => !answers e

/-- The events `es` queue only resets, which carry no text, and open nothing. -/
structure QueuesResets (es : List (CallsEv Message)) : Prop where
  resets : OwedResets es
  unanswered : AnswersNone es = true

namespace QueuesResets

theorem of_none (none_ : NoConnRst es = true) (unanswered : AnswersNone es = true := by rfl) : QueuesResets es :=
  ⟨.of_none none_, unanswered⟩

theorem append {more : List (CallsEv Message)} (first : QueuesResets es) (second : QueuesResets more) :
    QueuesResets (es ++ more) :=
  ⟨first.resets.append second.resets, by
    rw [AnswersNone, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨first.unanswered, second.unanswered⟩⟩

theorem cons {e : CallsEv Message} (first : QueuesResets [e]) (rest : QueuesResets es) : QueuesResets (e :: es) :=
  first.append rest

theorem of_hosts {Source : Type} (xs : List Source) (host : Source → HostEv Message)
    (quiet : ∀ x ∈ xs, answers (.host (host x)) = false) : QueuesResets (xs.map fun x => .host (host x)) :=
  ⟨.of_hosts xs host, List.all_eq_true.mpr (List.forall_mem_map.mpr fun x member => congrArg Bool.not (quiet x member))⟩

theorem of_unrecorded (none_ : toHostLog es = []) : QueuesResets es := by
  refine ⟨.of_unrecorded none_, List.all_eq_true.mpr fun e member => ?_⟩
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  rw [toHostLog_append] at none_
  have here := (List.append_eq_nil_iff.mp none_).2
  cases e <;> first | rfl | cases here

/-- A segment that the connection takes opens nothing if it is no first SYN of a passive one. -/
theorem of_received {nm : Nat} {pair : Option (Lookup.Pair Address)} {opened : Option Opens} {x : Rx} {m : RecvMore}
    (later : x.seg.isInitialSyn = true → x.d.action = .process → x.d.activeOpen = true) :
    QueuesResets (Message := Message) [.host (.conn nm ⟨pair, opened, .entry (.received x m)⟩)] :=
  .of_none rfl (by
    cases initial : x.seg.isInitialSyn <;> cases active : x.d.activeOpen <;>
      simp_all [AnswersNone, answers, opens])

/-- One that it doesn't process opens nothing. -/
theorem of_refused {nm : Nat} {pair : Option (Lookup.Pair Address)} {opened : Option Opens} {x : Rx} {m : RecvMore}
    (other : x.d.action ≠ .process) :
    QueuesResets (Message := Message) [.host (.conn nm ⟨pair, opened, .entry (.received x m)⟩)] :=
  .of_received fun _ taken => absurd taken other

end QueuesResets

/-- What the log `l` queues. -/
structure LogOwes (l : List (CallsEv Message)) : Prop where
  resets : OwedResets l
  last : EachAt AnswersLast l

theorem LogOwes.nil : LogOwes ([] : List (CallsEv Message)) := ⟨.nil, .nil⟩

theorem LogOwes.append (before : LogOwes l) (added : QueuesResets es) : LogOwes (l ++ es) := by
  refine ⟨before.resets.append added.resets, before.last.append (.quiet fun e member done => ?_)⟩
  have none_ : answers e = false := by simpa using List.all_eq_true.mp added.unanswered e member
  unfold AnswersLast
  split
  · cases none_
  · exact beq_eq_false_iff_ne.mp none_
  · exact fun opened => (Bool.false_ne_true (none_.symm.trans opened)).elim
  · trivial

/-- A connection opens, or a SYN,ACK with a cookie is queued. -/
theorem LogOwes.answer {e : CallsEv Message} (before : LogOwes l) (resets : OwedResets [e]) (last : AnswersLast l e) :
    LogOwes (l ++ [e]) :=
  ⟨before.resets.append resets, before.last.append (.one last)⟩

/-- A connection opens for the pair that the event names. -/
theorem LogOwes.opened {nm : Nat} {x : Tagged Message} {pair : Lookup.Pair Address} (before : LogOwes l) (shows : x.pair = some pair)
    (apart : NoneOwed l pair) (resets : OwedResets [CallsEv.host (.conn nm x)] := by exact .of_none rfl) :
    LogOwes (l ++ [.host (.conn nm x)]) :=
  before.answer resets fun _ _ names => names.1.1 _ shows ▸ apart

/-- A log grown by concrete events, none a reset for a segment and none an answer, still queues what it may. -/
macro "log_owes_kept" : tactic =>
  `(tactic| first
    | exact id
    | (intro before
       repeat (first | exact before | refine LogOwes.append ?_ (.of_none (by rfl) (by rfl)))
       done))

end TcpLayerTopInv
