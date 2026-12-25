import IpLayer.Top.Form.RunsBeside
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.FirstBlock4
import StackProofs.Top.Glue.PollNativeEventOwesNothing
import StackProofs.Acceptance.ControlOwed

/-! # A run in which every event is explained grows by steps that are explained

`ControlRun` asks three things of each event: `Explained`, `RoutedOwn` and `Arrived`. The record of IP has more to
say of an answer over IPv4 (`Answered4`). `AccountedLog` is a run with all four, and so a `ControlRun`. A run of more
such steps extends it. A step whose event makes no message has `RoutedOwn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- The event answers an ICMPv4 message, or takes back a refused IPv4 datagram. -/
def Asks4 : Whole.Ev → Prop
  | .icmp4 .. | .completeReasmIcmp4 .. | .handBack4 .. => True
  | _ => False

/-- Such an event leaves the messages owed as they are. What it makes owed is an IPv4 message, and goes to a first hop
of its own path at the time of the event.
A message put together that it answers has its first octets from one fragment. -/
structure Answered4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop where
  block : e.FirstBlock4 st
  kept : ∀ ev, wholeEvent e = some ev → Asks4 ev → st'.q.owed = st.q.owed ++ owedMadeBy ev
  routed : ∀ ev, wholeEvent e = some ev → Asks4 ev → ∀ more, st'.q.owed = st.q.owed ++ more → ∀ f ∈ more,
    byteAt f.bytes 0 / 16 = 4 ∧ ∃ now, ipNativeRoutedTime c₀ e = some now ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (takenIn e)) st.routes4 st.routes6 st.q.paths now
        (key4 f.bytes) f.nextHop

/-- Of another event it says nothing. -/
theorem Answered4.other {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (none_ : ∀ ev, wholeEvent e = some ev → ¬ Asks4 ev) : Answered4 c₀ st e st' where
  block ev _ is_ := by
    have known : wholeEvent e = some ev := by
      cases e with
      | evolved e => cases e <;> cases is_ <;> rfl
      | _ => cases is_
    have no := none_ ev known
    cases ev <;> first | trivial | exact absurd trivial no
  kept ev is_ asks := absurd asks (none_ ev is_)
  routed ev is_ asks := absurd asks (none_ ev is_)

/-- What `Explained`, `RoutedOwn`, `Arrived` and `Answered4` ask of a step to `st'`, `past` being when the errors
before it were owed. -/
def Accounted (c₀ : Config) (past : List Nat) (st : IpEvolvedState) (e : IpNativeRoutedEv)
    (st' : IpEvolvedState) : Prop :=
  StackAccept.Explained c₀ past st e ∧ StackAccept.RoutedOwn c₀ st st' e ∧ StackAccept.Arrived c₀ st e ∧
    Answered4 c₀ st e st'

/-- What the text asks of the step. -/
theorem Accounted.text {past : List Nat} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (accounted : Accounted c₀ past st e st') :
    StackAccept.Explained c₀ past st e ∧ StackAccept.RoutedOwn c₀ st st' e ∧ StackAccept.Arrived c₀ st e :=
  ⟨accounted.1, accounted.2.1, accounted.2.2.1⟩

/-- The log is a run of IP's rules to `st` in which every step is accounted for. -/
inductive AccountedLog (c₀ : Config) (start : IpEvolvedState → Prop) : List IpNativeRoutedEv → IpEvolvedState → Prop where
  | nil {st : IpEvolvedState} (made : start st) : AccountedLog c₀ start [] st
  | next {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (run : AccountedLog c₀ start log st)
      (step : IpNativeRoutedStep c₀ st e st') (accounted : Accounted c₀ (errors4 log) st e st') :
      AccountedLog c₀ start (log ++ [e]) st'

/-- Such a run is what the text asks for. -/
theorem AccountedLog.control {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : AccountedLog c₀ start log st) : ControlRun c₀ start log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step accounted before => exact .next before step accounted.1 accounted.2.1 accounted.2.2.1

/-- A step of the rules with all four. -/
def AccountedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeRoutedStep c₀ st e st' ∧ ∀ past, Accounted c₀ past st e st'

/-- A run of such steps. -/
abbrev AccountedRun (c₀ : Config) (st : IpEvolvedState) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (· = st) (AccountedStep c₀) es st'

theorem AccountedRun.steps {st st' : IpEvolvedState} {es : List IpNativeRoutedEv} (run : AccountedRun c₀ st es st') :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st' :=
  runs_step_imp And.left run

/-- A record in which every step is accounted for grows by such a run. -/
theorem AccountedRun.extends {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (run : AccountedRun c₀ st es st') (before : AccountedLog c₀ start l st) : AccountedLog c₀ start (l ++ es) st' := by
  induction run with
  | nil here => subst here; rw [List.append_nil]; exact before
  | snoc _ one grown =>
    rw [← List.append_assoc]
    exact .next grown one.1 (one.2 _)

/-- The two readings of the rule's event inside an event of IP's record agree. -/
theorem rule_of_wholeEvent {e : IpNativeRoutedEv} {ev : Whole.Ev} (is_ : wholeEvent e = some ev) :
    e.rule = some (ev, takenIn e) := by
  cases e with
  | evolved e => cases e <;> cases is_ <;> rfl
  | _ => cases is_

/-- A run whose further steps are accounted for is a run in which every step is. -/
theorem controlRun_append {start : IpEvolvedState → Prop} {log es : List IpNativeRoutedEv}
    {st st' : IpEvolvedState} (before : AccountedLog c₀ start log st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (each : ∀ done e later a b, es = done ++ e :: later →
      Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) done a → IpNativeRoutedStep c₀ a e b →
      Accounted c₀ (errors4 (log ++ done)) a e b) :
    AccountedLog c₀ start (log ++ es) st' := by
  induction more with
  | nil here => subst here; simpa using before
  | @snoc done a b e run step grown =>
    have earlier := grown fun d e' later a' b' split =>
      each d e' (later ++ [e]) a' b' (by rw [split]; simp)
    rw [← List.append_assoc]
    exact .next earlier step (each done e [] a b rfl run step)

/-- A step whose event makes no message has nothing to say of a hop. -/
theorem routedOwn_of_none {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') (made : owedMade e = []) : RoutedOwn c₀ st st' e := by
  intro _ more added f member
  rw [ipNativeRoutedStep_owes_nothing step made added] at member
  cases member

/-- The clock's own event is explained. -/
theorem controlled_age {past : List Nat} {st st' : IpEvolvedState} {now : Nat} {k4 k6}
    (step : IpNativeRoutedStep c₀ st (.evolved (.normal (.age now k4 k6))) st') :
    Accounted c₀ past st (.evolved (.normal (.age now k4 k6))) st' :=
  ⟨trivial, routedOwn_of_none step rfl, trivial, .other fun _ is_ => by cases is_; exact id⟩

end StackGlue.Poll
