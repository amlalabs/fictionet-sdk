import IpLayer.Top.Runs.PlainAnswer4
import IpLayer.Top.Runs.NoRedirect4
import IpLayer.Top.Runs.OwnMessage
import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed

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
  | .handBack4 .. | .errorBack .. | .age .. | .outTooBig .. | .refused .. => True
  | _ => False

/-- The host's answer to an ICMPv4 message. -/
def answer4 : Whole.Ev → List StackBoundary.Frame
  | .icmp4 _ _ _ _ _ owe | .completeReasmIcmp4 _ _ _ _ _ _ owe => owe
  | _ => []

/-- The answer to a packet that was put together was due when the memory refused its octets: it is an Echo Request. A message about a
reassembly that ended waits for no packet, and no IPv6 packet has a part here. -/
def LostDue4 (q : Whole.State) : Whole.Ev → Prop
  | .refused (.completed k) _ => (k matches .v4 ..) ∧ ∃ r n z body code, (k, r) ∈ q.reasm ∧ Finished r n z ∧
      Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧ v4Protocol (reassembledEcn4 z.header n code ++ body) = 1 ∧
      byteAt body 0 = 8
  | .refused (.ended ..) _ | .refused (.answer (.input (.ipv6 ..))) _ => False
  | _ => True

/-- The event is one an IPv4 packet makes, or takes a Redirect. It answers as `PlainAnswer4` says, and the answer goes to a first hop of its own path, at the time of the event, behind the messages owed. One that the memory refused was due. -/
def AnswerRule4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  (StackAccept.insideOnly e = false ∧ e.settingClock = none ∧ (e.rule = none → ReasmNoRedirect4 st.q → ¬ TakesNoRedirect c₀ e)) ∧
    ∀ ev address, e.rule = some (ev, address) → ev.AtArrival4 ∧ PlainAnswer4 st.q ev ∧ (answer4 ev ≠ [] →
    ∃ now, ipNativeRoutedTime c₀ e = some now ∧
      RoutedOwe4 (st.hostConfig c₀) address st.tried4 st.tried6 st.q.paths now (answer4 ev)) ∧
    (Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev) ∧ LostDue4 st.q ev

/-- The event asks nothing, or the messages it makes are there to see. -/
macro "keeps_owed4" : tactic =>
  `(tactic| first | exact False.elim | exact fun _ => rfl | exact fun _ => (List.append_nil _).symm)

variable {c₀ : Config} {st st' : IpEvolvedState}

private theorem arrivalEv4_ruled {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} :
    (arrivalEv4 ev t address sg4).rule ≠ none := by
  unfold arrivalEv4; split <;> exact nofun

theorem arrivalEv4_outside {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} :
    StackAccept.insideOnly (arrivalEv4 ev t address sg4) = false := by
  unfold arrivalEv4; split <;> rfl

private theorem arrivalEv4_unset {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} :
    (arrivalEv4 ev t address sg4).settingClock = none := by
  unfold arrivalEv4; split <;> rfl

/-- An event with no answer. -/
theorem answerRule4_quiet {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32}
    (kind : ev.AtArrival4) (none_ : answer4 ev = [])
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) (due : LostDue4 st.q ev := by trivial) :
    AnswerRule4 c₀ st (arrivalEv4 ev t address sg4) st' := by
  refine ⟨⟨arrivalEv4_outside, arrivalEv4_unset, fun none_ => absurd none_ arrivalEv4_ruled⟩, fun ev' _ is => ?_⟩
  have same : ev' = ev := by
    unfold arrivalEv4 at is
    cases named : address.v4 <;> cases sg4 <;> rw [named] at is <;> exact (congrArg Prod.fst (Option.some.inj is)).symm
  subst same
  refine ⟨kind, ?_, absurd none_, kept, due⟩
  cases ev' with
  | completeReasmIcmp4 | icmp4 => cases none_; trivial
  | _ => trivial

theorem answerRule4_normal {ev : Whole.Ev} (kind : ev.AtArrival4) (none_ : answer4 ev = [])
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) (due : LostDue4 st.q ev := by trivial) :
    AnswerRule4 c₀ st (.evolved (.normal ev)) st' :=
  answerRule4_quiet (t := 0#u64) (address := {}) (sg4 := none) kind none_ kept due

/-- A Redirect that came whole. -/
theorem answerRule4_redirect {t : Nat} {selected4 : Option U32} {p : List UInt8} {link : StackBoundary.LinkCast}
    {action : Icmp4Action} {taking : RedirectTaking} (redirect : IsRedirect4 p) :
    AnswerRule4 c₀ st (.routedRedirect4 t none p link action selected4 taking) st' :=
  ⟨⟨rfl, rfl, fun _ _ plain => plain _ _ (.head _) redirect⟩, fun _ _ no => by cases no⟩

/-- An event with an answer. -/
theorem answerRule4_answered {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32} {now : Nat}
    (kind : ev.AtArrival4) (empty : address.v4 = none → address = {})
    (clock : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now)
    (routed : RoutedOwe4 (st.hostConfig c₀) address st.tried4 st.tried6 st.q.paths now
      (answer4 ev)) (first : PlainAnswer4 st.q ev)
    (kept : Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev := by keeps_owed4) (due : LostDue4 st.q ev := by trivial) :
    AnswerRule4 c₀ st (arrivalEv4 ev t address sg4) st' := by
  refine ⟨⟨arrivalEv4_outside, arrivalEv4_unset, fun none_ => absurd none_ arrivalEv4_ruled⟩, fun ev' address' is => ?_⟩
  have same : (ev', address') = (ev, address) := by
    unfold arrivalEv4 at is
    cases named : address.v4 with
    | some d => rw [named] at is; exact (Option.some.inj is).symm
    | none => rw [named] at is; rw [empty named]; cases sg4 <;> exact (Option.some.inj is).symm
  cases same
  exact ⟨kind, first, fun _ => ⟨now, (arrivalEv4_reads _ _ _ _).2.2.2.2.trans clock, routed⟩, kept, due⟩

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

/-- No event of an arrival from the link is inside the host. -/
theorem RunsAnswered4.outside {st st' : IpEvolvedState} {es : List IpNativeRoutedEv} (run : RunsAnswered4 c₀ st es st') :
    es.any StackAccept.insideOnly = false := by
  induction run with
  | nil => rfl
  | @snoc _ _ _ e _ one ih =>
    have last : StackAccept.insideOnly e = false := by
      obtain ⟨⟨_, ended⟩, -⟩ | rule := one.2
      · cases e <;> first | rfl | cases ended
      · exact rule.1.1
    rw [List.any_append, ih, Bool.false_or, List.any_cons, last]; rfl

end StackGlue.Poll
