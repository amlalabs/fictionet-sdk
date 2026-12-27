import IpLayer.Top.Runs.PlainAnswer4
import IpLayer.Top.Runs.NoRedirect4
import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeReasmSweep

/-! # The events of an IPv4 packet that arrives, and the path of its answer

An event carries its answer to an ICMPv4 message, but the rules leave open where that answer goes.
`AnswerRule4` says it: to a first hop of the answer's own path; and what they leave open of the answer
itself (`PlainAnswer4`). Nothing is said here of the message
about a datagram the transport refused, or about a reassembly whose time is over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The kinds of event an IPv4 packet that arrives makes, until its datagram is taken or refused. -/
def _root_.FictionetSpec.Ip.Host.Whole.Ev.AtArrival4 : Whole.Ev → Prop
  | .recv4 .. | .icmp4 .. | .frag4 .. | .discardOverlap4 .. | .dropReasm4 ..
  | .completeReasm4 .. | .completeReasmIcmp4 .. | .releaseHeld ..
  | .handBack4 .. | .errorBack .. | .age .. | .outTooBig .. => True
  | _ => False

/-- The host's answer to an ICMPv4 message. -/
def answer4 : Whole.Ev → List StackBoundary.Frame
  | .icmp4 _ _ _ _ _ owe | .completeReasmIcmp4 _ _ _ _ _ _ owe => owe
  | _ => []

/-- The event is one an IPv4 packet makes, or takes a Redirect. It answers as `PlainAnswer4` says, and the answer goes to a first hop of its own path, at the time of the event, behind the messages owed. -/
def AnswerRule4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  (e.rule = none → ReasmNoRedirect4 st.q → ¬ TakesNoRedirect c₀ e) ∧ ∀ ev address, e.rule = some (ev, address) → ev.AtArrival4 ∧ PlainAnswer4 st.q ev ∧ (answer4 ev ≠ [] →
    ∃ now, ipNativeRoutedTime c₀ e = some now ∧
      RoutedOwe4 (hostConfigTaking (st.hostConfig c₀) address) st.routes4 st.routes6 st.q.paths now (answer4 ev)) ∧
    (Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev)

/-- The event asks nothing, or the messages it makes are there to see. -/
macro "keeps_owed4" : tactic =>
  `(tactic| first | exact False.elim | exact fun _ => rfl | exact fun _ => (List.append_nil _).symm)

variable {c₀ : Config} {st st' : IpEvolvedState}

private theorem arrivalEv4_ruled {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} :
    (arrivalEv4 ev t address sg4).rule ≠ none := by
  unfold arrivalEv4; split <;> exact nofun

/-- An event with no answer. -/
theorem answerRule4_quiet {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32}
    (kind : ev.AtArrival4) (none_ : answer4 ev = [])
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) :
    AnswerRule4 c₀ st (arrivalEv4 ev t address sg4) st' := by
  refine ⟨fun none_ => absurd none_ arrivalEv4_ruled, fun ev' _ is => ?_⟩
  have same : ev' = ev := by
    unfold arrivalEv4 at is
    cases named : address.v4 <;> cases sg4 <;> rw [named] at is <;> exact (congrArg Prod.fst (Option.some.inj is)).symm
  subst same
  refine ⟨kind, ?_, absurd none_, kept⟩
  cases ev' with
  | completeReasmIcmp4 | icmp4 => cases none_; trivial
  | _ => trivial

theorem answerRule4_normal {ev : Whole.Ev} (kind : ev.AtArrival4) (none_ : answer4 ev = [])
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) :
    AnswerRule4 c₀ st (.evolved (.normal ev)) st' :=
  answerRule4_quiet (t := 0#u64) (address := {}) (sg4 := none) kind none_ kept

/-- A Redirect that came whole. -/
theorem answerRule4_redirect {t : Nat} {selected4 : Option U32} {p : List UInt8} {link : StackBoundary.LinkCast}
    {action : Icmp4Action} {taking : RedirectTaking} (redirect : IsRedirect4 p) :
    AnswerRule4 c₀ st (.routedRedirect4 t none p link action selected4 taking) st' :=
  ⟨fun _ _ plain => plain _ _ (.head _) redirect, fun _ _ no => by cases no⟩

/-- An event with an answer. -/
theorem answerRule4_answered {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} {now : Nat}
    (kind : ev.AtArrival4) (empty : address.v4 = none → address = {})
    (clock : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now)
    (routed : RoutedOwe4 (hostConfigTaking (st.hostConfig c₀) address) st.routes4 st.routes6 st.q.paths now
      (answer4 ev)) (first : PlainAnswer4 st.q ev)
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) :
    AnswerRule4 c₀ st (arrivalEv4 ev t address sg4) st' := by
  refine ⟨fun none_ => absurd none_ arrivalEv4_ruled, fun ev' address' is => ?_⟩
  have same : (ev', address') = (ev, address) := by
    unfold arrivalEv4 at is
    cases named : address.v4 with
    | some d => rw [named] at is; exact (Option.some.inj is).symm
    | none => rw [named] at is; rw [empty named]; cases sg4 <;> exact (Option.some.inj is).symm
  cases same
  exact ⟨kind, first, fun _ => ⟨now, (arrivalEv4_reads _ _ _ _).2.2.2.2.trans clock, routed⟩, kept⟩

/-- A step of an IPv4 arrival: the end of a reassembly whose time is over, with all that the text asks, or one the
packet makes, with `AnswerRule4`. -/
def AnsweredStep4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeRoutedStep c₀ st e st' ∧
    ((∃ ended, e.reasmEnd = some ended) ∧ (∀ log, Accounted c₀ log st e st') ∨ AnswerRule4 c₀ st e st')

theorem AnsweredStep4.first {e : IpNativeRoutedEv} {st' : IpEvolvedState} (step : AnsweredStep4 c₀ st e st') :
    e.PlainAnswer4 st :=
  step.2.elim (fun ends => ends.1.elim fun _ named => IpNativeRoutedEv.plainAnswer4_of_end named)
    fun rule ev address is_ => (rule.2 ev address is_).2.1

/-- A run of such steps. -/
abbrev RunsAnswered4 (c₀ : Config) (st : IpEvolvedState) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (· = st) (AnsweredStep4 c₀) es st'

/-- The event hands no datagram back. -/
def HandsNoneBack (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e

end StackGlue.Poll
