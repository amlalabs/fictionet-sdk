import StackProofs.Top.Glue.PollNativeEventOwesNothing
import StackProofs.Acceptance.ControlOwed

/-! # A run in which every event is explained grows by steps that are explained

`ControlRun` asks three things of each event: `Explained`, `RoutedOwn` and `Arrived`. A run of more
steps, each with all three, extends it. A step whose event makes no message has `RoutedOwn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- What `Explained`, `RoutedOwn` and `Arrived` ask of a step to `st'`, `past` being when the errors
before it were owed. -/
def Accounted (c₀ : Config) (past : List Nat) (st : IpEvolvedState) (e : IpNativeRoutedEv)
    (st' : IpEvolvedState) : Prop :=
  StackAccept.Explained c₀ past st e ∧ StackAccept.RoutedOwn c₀ st st' e ∧ StackAccept.Arrived c₀ st e

/-- A run whose further steps are explained is a run in which every event is. -/
theorem controlRun_append {start : IpEvolvedState → Prop} {log es : List IpNativeRoutedEv}
    {st st' : IpEvolvedState} (before : ControlRun c₀ start log st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (each : ∀ done e later a b, es = done ++ e :: later →
      Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) done a → IpNativeRoutedStep c₀ a e b →
      Accounted c₀ (errors4 (log ++ done)) a e b) :
    ControlRun c₀ start (log ++ es) st' := by
  induction more with
  | nil here => subst here; simpa using before
  | @snoc done a b e run step grown =>
    have earlier := grown fun d e' later a' b' split =>
      each d e' (later ++ [e]) a' b' (by rw [split]; simp)
    obtain ⟨explained, routed, arrived⟩ := each done e [] a b rfl run step
    rw [← List.append_assoc]
    exact .next earlier step explained routed arrived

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
  ⟨trivial, routedOwn_of_none step rfl, trivial⟩

#print axioms controlRun_append
#print axioms routedOwn_of_none
#print axioms controlled_age

end StackGlue.Poll
