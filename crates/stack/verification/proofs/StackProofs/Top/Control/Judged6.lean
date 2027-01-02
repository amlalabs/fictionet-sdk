import IpLayer.Top.Form.RunsBeside
import IpLayer.Top.Routed.At
import StackProofs.Top.Glue.PollControlOther

/-! # Steps of IP's record in which every event about a covered IPv6 packet is accounted for

`JudgedStep c₀ st e st'`: a step of the rules, and what `ControlRun` asks of it, when the packet the
event judges is `Covered6`. A record grows by such steps and stays accounted for (`AccountedLog`).

`Covered6` names the packets the lemmas do not cover: on a link with an MTU below 1280, a fragment to a group,
come whole or made by a reassembly, that is dropped in silence, whatever the reason, with data that a packet of
1500 octets has room for and its Fragment header in the first 128 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- The IPv6 packet the event judges: one that came, or the one a reassembly makes. -/
def judged6 : Whole.Ev → Option (List UInt8)
  | .recv6 p .. | .frag6 _ p .. | .reject6 _ p .. | .icmp6 _ p .. => some p
  | .completeReasm6 _ full .. | .completeReasmIcmp6 _ _ full .. | .completeReasmFrag6 _ _ full ..
  | .completeReasmReject6 _ _ full .. => some full
  | _ => none

/-- The lemmas for the events of an IPv6 packet cover the packet `ev` judges. -/
def Covered6 (c₀ : Config) (ev : Whole.Ev) (p : List UInt8) : Prop :=
  (∃ group, ev = .recv6 p group .none ∨ ∃ k, ev = .completeReasm6 k p group .none) →
    c₀.mtu.val < 1280 → multicast6 (destination6 p) = true →
    ∀ position field, walked (Hosted.host ⟨c₀, [], ⟨[], [], []⟩, [], [], [], []⟩) p = .fragment position field →
      (piece6 p (limit6 p) position).bytes = [] ∨ 128 < position ∨
        1500 < 40 + (piece6 p (limit6 p) position).finish

/-- The event judges no IPv6 packet, or one that is covered. -/
def CoveredEvent (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev p, wholeEvent e = some ev → judged6 ev = some p → Covered6 c₀ ev p

/-- A step of the rules that changes no settings, accounted for when its packet is covered. -/
def JudgedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeRoutedStep c₀ st e st' ∧ e.settingClock = none ∧ (CoveredEvent c₀ e → ∀ log, Accounted c₀ log st e st')

/-- An event about no packet to be judged is accounted for. -/
theorem judgedStep_plain (step : IpNativeRoutedStep c₀ st e st')
    (plain : ∀ ev, wholeEvent e = some ev → plainEvent ev = true)
    (quiet : Orderly c₀ st e := by exact ⟨rfl, rfl, nofun, nofun, trivial⟩) (unset : e.settingClock = none := by rfl) :
    JudgedStep c₀ st e st' :=
  ⟨step, unset, fun _ _ => controlled_plain step plain quiet⟩

/-- The steps of a judged run are steps of the rules. -/
theorem steps_of_judged {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st' :=
  runs_step_imp And.left run

/-- The event is about no packet to be judged (`plainEvent`), or is none of the rules' own, and no packet it sends leaves a
route, nor is it a fragment that crossed inside the host, a change of the settings, a Redirect, or an IPv6 SEND. -/
def unjudged (e : IpNativeRoutedEv) : Bool :=
  !(e.leavesRoute || e.partInside || e.settingClock.isSome || (sent6 e).isSome || e.redirect4.isSome) &&
    (wholeEvent e).all plainEvent

theorem plain_of_unjudged (about : unjudged e = true) : ∀ ev, wholeEvent e = some ev → plainEvent ev = true := by
  intro ev is_
  simpa [is_] using (Bool.and_eq_true_iff.mp about).2

theorem quiet_of_unjudged (about : unjudged e = true) : Orderly c₀ st e := by
  have quiet := (Bool.and_eq_true_iff.mp about).1
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at quiet
  exact ⟨quiet.1.1.1.1, quiet.1.1.1.2, fun t is_ => by simp [is_] at quiet, fun _ _ is_ => by simp [is_] at quiet,
    by cases e <;> trivial⟩

theorem unset_of_unjudged (about : unjudged e = true) : e.settingClock = none := by
  have quiet := (Bool.and_eq_true_iff.mp about).1
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at quiet
  simpa using quiet.1.1.2

/-- Judged steps change no settings. -/
theorem unset_of_judged {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') :
    ∀ e ∈ es, e.settingClock = none := by
  induction run with
  | nil => exact List.forall_mem_nil _
  | snoc _ one ih => exact List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr one.2.1⟩

/-- A run of events about no packet to be judged is one of judged steps. -/
theorem runs_judged {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (about : es.all unjudged = true) : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st' := by
  induction run with
  | nil same => exact .nil same
  | snoc _ step ih =>
    rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at about
    exact (ih about.1).snoc (judgedStep_plain step (plain_of_unjudged about.2) (quiet_of_unjudged about.2)
      (unset_of_unjudged about.2))

/-- Behind any log, such steps are accounted for. -/
theorem AccountedMore.of_judged {l es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st')
    (covered : ∀ e ∈ es, CoveredEvent c₀ e) : AccountedMore c₀ l st es st' := by
  induction run with
  | nil same => subst same; exact .nil
  | @snoc log a b e _ one ih =>
    exact .next (ih fun x inside => covered x (List.mem_append_left _ inside)) one.1
      (one.2.2 (covered e (List.mem_append_right log (List.mem_singleton_self e))) _)

end StackGlue.Poll
