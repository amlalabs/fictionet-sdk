import IpLayer.Top.Runs.OneRoute4
import IpLayer.Top.Form.RunsBeside
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.HandedUp4
import IpLayer.Top.Runs.PlainAnswer4
import IpLayer.Top.Runs.CleanParts
import IpLayer.Top.Runs.Hops4
import StackProofs.Top.Glue.PollNativeEventOwesNothing
import StackProofs.Acceptance.ControlOwed

/-! # A run in which every event is explained grows by steps that are explained

`ControlRun` asks three things of each event: `Explained`, `RoutedOwn` and `Arrived`. The record of IP has more to
say of an answer over IPv4 (`Answered4`) and of a refused datagram (`Returned4`). `AccountedLog` is a run with all
five, and so a `ControlRun`. A run of more
such steps extends it. A step whose event makes no message has `RoutedOwn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- The event answers an ICMPv4 message, takes back a refused IPv4 datagram, or ends an IPv4 reassembly. -/
def Asks4 : Whole.Ev → Prop
  | .icmp4 .. | .completeReasmIcmp4 .. | .handBack4 .. | .expireReasm4 .. => True
  | _ => False

/-- The event puts its messages behind those owed, and leaves the routes. -/
structure Adds4 (q : Whole.State) (ev : Whole.Ev) (q' : Whole.State) : Prop where
  owed : q'.owed = q.owed ++ owedMadeBy ev
  routes : q'.paths.routes = q.paths.routes

/-- Such an event leaves the messages owed and the routes as they are. An IPv4 message it makes owed goes to a first hop of its own
path at the time of the event. What the rules leave open of the answer is as `PlainAnswer4` says. -/
structure Answered4 (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop where
  block : e.PlainAnswer4 st
  kept : ∀ ev, wholeEvent e = some ev → Asks4 ev → Adds4 st.q ev st'.q
  routed : ∀ ev, wholeEvent e = some ev → Asks4 ev → ∀ f ∈ owedMadeBy ev, byteAt f.bytes 0 / 16 = 4 →
    ∃ now, ipNativeRoutedTime c₀ e = some now ∧ (takenIn e).OnlySelf4 f.bytes ∧
      OrderedFirstHopWithStatic (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))) st.tried4 st.tried6
        st.q.paths now (key4 f.bytes) f.nextHop

/-- Of another event it says nothing. -/
theorem Answered4.other {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (none_ : ∀ ev, wholeEvent e = some ev → ¬ Asks4 ev) : Answered4 c₀ st e st' where
  block ev _ is_ := by
    have known : wholeEvent e = some ev := by
      cases e with
      | evolved e => cases e <;> cases is_ <;> rfl
      | inHost => cases is_; rfl
      | _ => cases is_
    have no := none_ ev known
    cases ev <;> first | trivial | exact absurd trivial no
  kept ev is_ asks := absurd asks (none_ ev is_)
  routed ev is_ asks := absurd asks (none_ ev is_)

/-- A refused IPv4 datagram that the event takes back, unless it crossed no link, has the sender and the Identification of a
packet that came before, in `log`. -/
def Returned4 (c₀ : Config) (log : List IpNativeRoutedEv) (e : IpNativeRoutedEv) : Prop :=
  insideOnly e = false → ∀ now p link why owe, wholeEvent e = some (.handBack4 now p link why owe) →
    SenderCame4 (log.flatMap (ipNativeRoutedBelow c₀)) p

/-- An event that takes back a refused IPv4 datagram shows it. -/
theorem hand_back_shown {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} {owe : List StackBoundary.Frame}
    (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some (.handBack4 t p link why owe)) :
    .handBack p link why ∈ ipNativeRoutedAbove c₀ e := by
  cases e with
  | evolved e =>
    cases e with
    | normal | routed | taken => cases is_; exact List.mem_singleton.mpr rfl
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, same, _⟩ := step.1; subst same; cases is_
    | routedWrap6 => obtain ⟨_, _, _, _, same, _⟩ := step.1; subst same; cases is_
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, reports⟩ := step.1
      rcases reports with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> (subst report; cases is_)
    | _ => cases is_
  | inHost => cases is_; exact List.mem_singleton.mpr rfl
  | _ => cases is_

/-- Of an event that takes none back it says nothing. -/
theorem Returned4.none {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') (none_ : ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e) :
    Returned4 c₀ log e :=
  fun _ _ p link why _ is_ => (none_ p link why (hand_back_shown step is_)).elim

/-- The IPv6 SEND that goes to the link in the event, with its packet. -/
def sent6 : IpNativeRoutedEv → Option (Send × StackBoundary.Frame)
  | .evolved (.routedWrap6 (.send6 _ req [frame] _) ..) => some (req, frame)
  | _ => none

/-- No packet that the event sends leaves a route, and no fragment crosses inside the host. A change of the settings finds sound
headers on the fragments owed. An IPv6 packet is no longer than the estimate of its path: a larger one may go as a probe (RFC 8201
4), which this host never sends. A Redirect put together from fragments is as they came (`InOrder4`). -/
structure Orderly (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop where
  path : e.leavesRoute = false
  whole : e.partInside = false
  clean : ∀ t, e.settingClock = some t → CleanParts st.q.owed
  within6 : ∀ req frame, sent6 e = some (req, frame) →
    frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (sendKey req)
  joined : e.InOrder4 st

/-- What `Explained`, `RoutedOwn`, `Arrived`, `Answered4`, `Returned4` and `Orderly` ask of a step to `st'` behind `log`. -/
def Accounted (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) (e : IpNativeRoutedEv)
    (st' : IpEvolvedState) : Prop :=
  StackAccept.Explained c₀ (errors4 log) st e ∧ StackAccept.RoutedOwn c₀ st st' e ∧ StackAccept.Arrived c₀ st e ∧
    Answered4 c₀ st e st' ∧ Returned4 c₀ log e ∧ Orderly c₀ st e

/-- What the text asks of the step. -/
theorem Accounted.text {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (accounted : Accounted c₀ log st e st') :
    StackAccept.Explained c₀ (errors4 log) st e ∧ StackAccept.RoutedOwn c₀ st st' e ∧ StackAccept.Arrived c₀ st e :=
  ⟨accounted.1, accounted.2.1, accounted.2.2.1⟩

/-- The log is a run of IP's rules to `st` in which every step is accounted for. -/
inductive AccountedLog (c₀ : Config) (start : IpEvolvedState → Prop) : List IpNativeRoutedEv → IpEvolvedState → Prop where
  | nil {st : IpEvolvedState} (made : start st) : AccountedLog c₀ start [] st
  | next {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (run : AccountedLog c₀ start log st)
      (step : IpNativeRoutedStep c₀ st e st') (accounted : Accounted c₀ log st e st') :
      AccountedLog c₀ start (log ++ [e]) st'

/-- The events `more` lead from `st` to `st'`, and every step is accounted for behind `log` and those before it. -/
inductive AccountedMore (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) :
    List IpNativeRoutedEv → IpEvolvedState → Prop where
  | nil : AccountedMore c₀ log st [] st
  | next {more : List IpNativeRoutedEv} {a b : IpEvolvedState} {e : IpNativeRoutedEv} (run : AccountedMore c₀ log st more a)
      (step : IpNativeRoutedStep c₀ a e b) (accounted : Accounted c₀ (log ++ more) a e b) :
      AccountedMore c₀ log st (more ++ [e]) b

/-- A log in which every step is accounted for grows by such events. -/
theorem AccountedMore.extends {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (more : AccountedMore c₀ l st es st') (before : AccountedLog c₀ start l st) : AccountedLog c₀ start (l ++ es) st' := by
  induction more with
  | nil => rwa [List.append_nil]
  | next _ step accounted grown => rw [← List.append_assoc]; exact .next grown step accounted

theorem AccountedMore.append {l es later : List IpNativeRoutedEv} {st a b : IpEvolvedState} (first : AccountedMore c₀ l st es a)
    (second : AccountedMore c₀ (l ++ es) a later b) : AccountedMore c₀ l st (es ++ later) b := by
  induction second with
  | nil => rwa [List.append_nil]
  | next _ step accounted grown =>
    rw [← List.append_assoc]; exact .next grown step (by rwa [← List.append_assoc])

/-- No fragment crossed inside the host. -/
theorem AccountedLog.whole {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : AccountedLog c₀ start log st) : ∀ e ∈ log, e.partInside = false := by
  induction run with
  | nil => exact fun _ member => (List.not_mem_nil member).elim
  | next _ _ accounted ih =>
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact ih e old
    · rw [List.mem_singleton.mp new]; exact accounted.2.2.2.2.2.whole

/-- Such a run is what the text asks for. -/
theorem AccountedLog.control {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : AccountedLog c₀ start log st) : ControlRun c₀ start log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step accounted before => exact .next before step accounted.1 accounted.2.1 accounted.2.2.1

/-- A step of the rules with all six, whatever came before. -/
def AccountedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeRoutedStep c₀ st e st' ∧ ∀ log, Accounted c₀ log st e st'

/-- A run of such steps. -/
abbrev AccountedRun (c₀ : Config) (st : IpEvolvedState) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (· = st) (AccountedStep c₀) es st'

theorem AccountedRun.steps {st st' : IpEvolvedState} {es : List IpNativeRoutedEv} (run : AccountedRun c₀ st es st') :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st' :=
  runs_step_imp And.left run

/-- Such a run goes behind any log. -/
theorem AccountedRun.more {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState} (run : AccountedRun c₀ st es st') :
    AccountedMore c₀ l st es st' := by
  induction run with
  | nil here => subst here; exact .nil
  | snoc _ one grown => exact .next grown one.1 (one.2 _)

/-- IP and the text see the host the same way at an event. -/
theorem seen_eq_seenBy (e : IpNativeRoutedEv) (cfg : HostConfig) : e.seen cfg = seenBy e cfg := by
  cases e <;> rfl

/-- The two readings of the rule's event inside an event of IP's record agree. -/
theorem rule_of_wholeEvent {e : IpNativeRoutedEv} {ev : Whole.Ev} (is_ : wholeEvent e = some ev) :
    e.rule = some (ev, takenIn e) := by
  cases e with
  | evolved e => cases e <;> cases is_ <;> rfl
  | inHost => cases is_; rfl
  | _ => cases is_

theorem wholeEvent_of_rule {e : IpNativeRoutedEv} {ev : Whole.Ev} {address : TakenAddress} (rule : e.rule = some (ev, address)) :
    wholeEvent e = some ev := by
  cases e with
  | evolved e => cases e <;> cases rule <;> rfl
  | inHost => cases rule; rfl
  | _ => cases rule

theorem rule_of_none {e : IpNativeRoutedEv} (none_ : wholeEvent e = none) : e.rule = none := by
  cases rule : e.rule with
  | none => rfl
  | some => exact nomatch none_.symm.trans (wholeEvent_of_rule rule)

/-- Whether a packet that is sent leaves a route is said by the rule's event. -/
theorem leavesRoute_of_whole {e : IpNativeRoutedEv} {ev : Whole.Ev} (is_ : wholeEvent e = some ev)
    (quiet : IpLayerTop.leavesRoute ev = false) : e.leavesRoute = false := by
  cases e with
  | evolved e => cases e <;> cases is_ <;> first | exact quiet | rfl
  | _ => rfl

/-- An event of the rules changes no settings. -/
theorem settingClock_of_whole {e : IpNativeRoutedEv} {ev : Whole.Ev} (is_ : wholeEvent e = some ev) {t : U64} :
    e.settingClock ≠ some t := by
  cases e with
  | evolved e => cases e <;> cases is_ <;> nofun
  | _ => nofun

theorem leavesRoute_of_none {e : IpNativeRoutedEv} (none_ : wholeEvent e = none) : e.leavesRoute = false := by
  cases e with
  | evolved e => cases e <;> first | rfl | cases none_
  | _ => rfl

/-- An event of the rules whose packets leave no route is in order, unless a fragment crosses in it. -/
theorem Orderly.of_whole {st : IpEvolvedState} {e : IpNativeRoutedEv} {ev : Whole.Ev} (is_ : wholeEvent e = some ev)
    (quiet : IpLayerTop.leavesRoute ev = false) (whole : e.partInside = false) : Orderly c₀ st e where
  path := leavesRoute_of_whole is_ quiet
  whole
  clean := fun _ same => absurd same (settingClock_of_whole is_)
  within6 := fun req frame sent => by
    unfold sent6 at sent
    split at sent <;> cases sent
    cases is_
    cases quiet
  joined := by cases e <;> trivial

/-- An event that is none of the rules' own is in order, if a change of the settings finds sound headers. -/
theorem Orderly.of_none {st : IpEvolvedState} {e : IpNativeRoutedEv} (none_ : wholeEvent e = none) (whole : e.partInside = false)
    (clean : ∀ t, e.settingClock = some t → CleanParts st.q.owed) (joined : e.InOrder4 st) : Orderly c₀ st e where
  path := leavesRoute_of_none none_
  whole
  clean
  joined
  within6 := fun req frame sent => by
    unfold sent6 at sent
    split at sent <;> cases sent
    cases none_

/-- Steps of the rules that are each accounted for behind what came before. -/
theorem AccountedMore.of_steps {log es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (each : ∀ done e later a b, es = done ++ e :: later →
      Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) done a → IpNativeRoutedStep c₀ a e b →
      Accounted c₀ (log ++ done) a e b) :
    AccountedMore c₀ log st es st' := by
  induction more with
  | nil here => subst here; exact .nil
  | @snoc done a b e run step grown =>
    exact .next (grown fun d e' later a' b' split => each d e' (later ++ [e]) a' b' (by rw [split]; simp)) step
      (each done e [] a b rfl run step)

/-- A step whose event makes no message has nothing to say of a hop. -/
theorem routedOwn_of_none {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') (made : owedMade e = []) : RoutedOwn c₀ st st' e := by
  intro _ more added f member
  rw [ipNativeRoutedStep_owes_nothing step made added] at member
  cases member

end StackGlue.Poll
