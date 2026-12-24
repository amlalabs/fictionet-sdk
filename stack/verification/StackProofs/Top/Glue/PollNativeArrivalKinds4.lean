import StackProofs.Top.Glue.PollNativeEndReason6
import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeReasmSweep

/-! # The events of an IPv4 packet that arrives, and the path of its answer

An event carries its answer to an ICMPv4 message, but the rules leave open where that answer goes.
`ArrivalRule4` says it: to a first hop of the answer's own path. Nothing is said here of the message
about a datagram the transport refused, or about a reassembly whose time is over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event of the host's rules inside an event of the record, and the address it takes in. -/
def _root_.IpLayerTop.IpNativeRoutedEv.rule : IpNativeRoutedEv → Option (Whole.Ev × TakenAddress)
  | .evolved (.taken ev _ address ..) => some (ev, address)
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) | .evolved (.configuredReconfig6 ev ..) => some (ev, {})
  | _ => none

/-- The kinds of event an IPv4 packet that arrives makes, until its datagram is taken or refused. -/
def _root_.FictionetSpec.Ip.Host.Whole.Ev.AtArrival4 : Whole.Ev → Prop
  | .recv4 .. | .icmp4 .. | .frag4 .. | .discardOverlap4 .. | .dropFull4 .. | .dropReasm4 ..
  | .completeReasm4 .. | .completeReasmIcmp4 .. | .releaseHeld ..
  | .handBack4 .. | .errorBack .. | .age .. | .outTooBig .. => True
  | _ => False

/-- The host's answer to an ICMPv4 message. -/
def answer4 : Whole.Ev → List StackBoundary.Frame
  | .icmp4 _ _ _ _ _ owe | .completeReasmIcmp4 _ _ _ _ _ _ owe => owe
  | _ => []

/-- The event is one an IPv4 packet makes, and its answer goes to a first hop of its own path, at the
time of the event or of the last step. -/
def AnswerRule4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev address, e.rule = some (ev, address) → ev.AtArrival4 ∧
    ∃ now, (now = st.q.aged ∨ ipNativeRoutedTime c₀ e = some now) ∧
      RoutedOwe4 (hostConfigTaking (st.hostConfig c₀) address) st.routes4 st.routes6 st.q.paths now (answer4 ev)

/-- An event of an IPv4 arrival: one of the timer, read with working IPv4 routes, or one the packet makes. -/
def ArrivalRule4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  (WorkingRoutes4 st ∧ TimerEvent c₀ st e) ∨ AnswerRule4 c₀ st e

variable {c₀ : Config} {st : IpEvolvedState}

/-- An event with no answer. -/
theorem arrivalRule4_quiet {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32}
    (kind : ev.AtArrival4) (none_ : answer4 ev = []) : ArrivalRule4 c₀ st (arrivalEv4 ev t address sg4) := by
  refine .inr ?_
  intro ev' _ is
  have same : ev' = ev := by
    unfold arrivalEv4 at is
    cases named : address.v4 <;> cases sg4 <;> rw [named] at is <;> exact (congrArg Prod.fst (Option.some.inj is)).symm
  subst same
  exact ⟨kind, _, .inl rfl, none_ ▸ .nil⟩

theorem arrivalRule4_normal {ev : Whole.Ev} (kind : ev.AtArrival4) (none_ : answer4 ev = []) :
    ArrivalRule4 c₀ st (.evolved (.normal ev)) :=
  arrivalRule4_quiet (t := 0#u64) (address := {}) (sg4 := none) kind none_

/-- An event with an answer. -/
theorem arrivalRule4_answered {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} {now : Nat}
    (kind : ev.AtArrival4) (empty : address.v4 = none → address = {})
    (clock : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now)
    (routed : RoutedOwe4 (hostConfigTaking (st.hostConfig c₀) address) st.routes4 st.routes6 st.q.paths now
      (answer4 ev)) : ArrivalRule4 c₀ st (arrivalEv4 ev t address sg4) := by
  refine .inr ?_
  intro ev' address' is
  have same : (ev', address') = (ev, address) := by
    unfold arrivalEv4 at is
    cases named : address.v4 with
    | some d => rw [named] at is; exact (Option.some.inj is).symm
    | none => rw [named] at is; rw [empty named]; cases sg4 <;> exact (Option.some.inj is).symm
  cases same
  exact ⟨kind, now, .inr ((arrivalEv4_reads _ _ _ _).2.2.2.2.trans clock), routed⟩

/-- A run of the events of an IPv4 arrival, each answer on its own path. -/
abbrev RunsAnswered4 (c₀ : Config) (st : IpEvolvedState) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ ArrivalRule4 c₀ a e) es st'

/-- The event hands no datagram back. -/
def HandsNoneBack (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e

#print axioms arrivalRule4_quiet
#print axioms arrivalRule4_answered

end StackGlue.Poll
