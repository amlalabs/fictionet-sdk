import IpLayer.Top.Form.RunsBeside
import StackProofs.Top.Glue.PollControlOther
<<<<<<< HEAD
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared
import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
=======
import StackProofs.Top.Glue.PollEntryIpTakenAccept
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))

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
  | .recv6 p .. | .frag6 _ p .. | .dropFull6 _ p .. | .reject6 _ p .. | .icmp6 _ p .. => some p
  | .completeReasm6 _ full .. | .completeReasmIcmp6 _ _ full .. | .completeReasmFrag6 _ _ full ..
  | .completeReasmReject6 _ _ full .. => some full
  | _ => none

/-- The lemmas for the events of an IPv6 packet cover the packet `ev` judges. -/
def Covered6 (c₀ : Config) (ev : Whole.Ev) (p : List UInt8) : Prop :=
  (∃ group, ev = .recv6 p group .none ∨ ∃ k, ev = .completeReasm6 k p group .none) →
    c₀.mtu.val < 1280 → multicast6 (destination6 p) = true →
    ∀ position field, walked (Hosted.host ⟨c₀, [], [], [], [], [], []⟩) p = .fragment position field →
      (piece6 p (limit6 p) position).bytes = [] ∨ 128 < position ∨
        1500 < 40 + (piece6 p (limit6 p) position).finish

/-- The event judges no IPv6 packet, or one that is covered. -/
def CoveredEvent (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev p, wholeEvent e = some ev → judged6 ev = some p → Covered6 c₀ ev p

/-- A step of the rules, accounted for when its packet is covered. -/
def JudgedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
<<<<<<< HEAD
  IpNativeRoutedStep c₀ st e st' ∧ (CoveredEvent c₀ e → ∀ log, Accounted c₀ log st e st')

/-- What is asked of an event does not read the parts of the IPv6 table that a step leaves alone. -/
theorem Accounted.withSix {log : List IpNativeRoutedEv} (accounted : Accounted c₀ log st e st') (real : Whole.Six)
    (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    Accounted c₀ log { st with q := { st.q with six := real } } e { st' with q := { st'.q with six := real } } := by
  have cfg := IpEvolvedState.hostConfig_withSix c₀ st real held router
  have refusal {now : Nat} {p : List UInt8} {group : Bool} (quiet : StackAccept.QuietError6 c₀ st now p group) :
      StackAccept.QuietError6 c₀ { st with q := { st.q with six := real } } now p group := by
    rcases quiet with h | h | h | h | h
    · exact .forbidden (by rw [cfg]; exact h)
    · exact .limit h
    · exact .ring h
    · exact .noHop (by rw [cfg]; exact h)
    · exact .noAddress (by rw [cfg]; exact h)
  obtain ⟨explained, routed, arrived, answered, returned⟩ := accounted
  refine ⟨?_, fun known more added f inside => ?_, ?_,
    ⟨answered.block, answered.kept, by rw [cfg]; exact answered.routed⟩, returned⟩
  · unfold Explained at explained ⊢
    split at explained
    · refine ⟨explained.1, fun none_ => ?_⟩
      obtain ⟨at_, time, quiet⟩ := explained.2 none_
      refine ⟨at_, time, ?_⟩
      rcases quiet with h | h | h | h | h | h | h
      · exact .forbidden (by rw [cfg]; exact h)
      · exact .gone (by rw [cfg]; exact h)
      · exact .groupFrame h
      · exact .limit h
      · exact .ring h
      · exact .noHop (by rw [cfg]; exact h)
      · exact .tooLong h
    · exact ⟨explained.1, fun none_ => refusal (explained.2 none_)⟩
    · obtain ⟨r, member, quiet⟩ := explained
      refine ⟨r, member, ?_⟩
      rcases quiet with h | h | ⟨z, first, h⟩
      · exact .noFirst h
      · exact .overlap h
      · exact .noError z first (refusal h)
    · exact fun unknown => refusal (explained unknown)
    · exact fun unknown => refusal (explained unknown)
    · trivial
  · obtain ⟨now, when_, hop⟩ := routed known more added f inside
    exact ⟨now, when_, by rw [cfg]; exact hop⟩
  · unfold Arrived at arrived ⊢
    rw [cfg]
    exact arrived
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
  IpNativeRoutedStep c₀ st e st' ∧ (CoveredEvent c₀ e → ∀ past, Accounted c₀ past st e st')

/-- The walk of the headers reads nothing of the host but its rules for headers and options. -/
theorem walked_hostOf (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (taken : TakenAddress) (p : List UInt8) :
    walked (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p = walked (hostOf c₀ [] [] [] []) p := by
  rw [walked, walked, walkFrom_same (cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) taken)
    (other := hostOf c₀ [] [] [] []) rfl rfl]

/-- What is asked of an event does not read the parts of the IPv6 table that a step leaves alone. -/
theorem Accounted.withSix {past : List Nat} (accounted : Accounted c₀ past st e st') (real : Whole.Six)
    (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    Accounted c₀ past { st with q := { st.q with six := real } } e { st' with q := { st'.q with six := real } } := by
  have cfg := IpEvolvedState.hostConfig_withSix c₀ st real held router
  have refusal {now : Nat} {p : List UInt8} {group : Bool} (quiet : StackAccept.QuietError6 c₀ st now p group) :
      StackAccept.QuietError6 c₀ { st with q := { st.q with six := real } } now p group := by
    rcases quiet with h | h | h | h | h
    · exact .forbidden (by rw [cfg]; exact h)
    · exact .limit h
    · exact .ring h
    · exact .noHop (by rw [cfg]; exact h)
    · exact .noAddress (by rw [cfg]; exact h)
  obtain ⟨explained, routed, arrived⟩ := accounted
  refine ⟨?_, fun known more added f inside => ?_, ?_⟩
  · unfold Explained at explained ⊢
    split at explained
    · refine ⟨explained.1, fun none_ => ?_⟩
      obtain ⟨at_, time, quiet⟩ := explained.2 none_
      refine ⟨at_, time, ?_⟩
      rcases quiet with h | h | h | h | h | h | h
      · exact .forbidden (by rw [cfg]; exact h)
      · exact .gone (by rw [cfg]; exact h)
      · exact .groupFrame h
      · exact .limit h
      · exact .ring h
      · exact .noHop (by rw [cfg]; exact h)
      · exact .tooLong h
    · exact ⟨explained.1, fun none_ => refusal (explained.2 none_)⟩
    · obtain ⟨r, member, quiet⟩ := explained
      refine ⟨r, member, ?_⟩
      rcases quiet with h | h | ⟨z, first, h⟩
      · exact .noFirst h
      · exact .overlap h
      · exact .noError z first (refusal h)
    · trivial
  · obtain ⟨now, when_, hop⟩ := routed known more added f inside
    exact ⟨now, when_, by rw [cfg]; exact hop⟩
  · unfold Arrived at arrived ⊢
    rw [cfg]
    exact arrived
=======
  IpNativeRoutedStep c₀ st e st' ∧ (CoveredEvent c₀ e → ∀ past, Accounted c₀ past st e st')

/-- The walk of the headers reads nothing of the host but its rules for headers and options. -/
theorem walked_hostOf (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (taken : TakenAddress) (p : List UInt8) :
    walked (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p = walked (hostOf c₀ [] ⟨[], []⟩ [] []) p := by
  rw [walked, walked, walkFrom_same (cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) taken)
    (other := hostOf c₀ [] ⟨[], []⟩ [] []) rfl rfl]
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))

/-- An event about no packet to be judged is accounted for. -/
theorem judgedStep_plain (step : IpNativeRoutedStep c₀ st e st')
    (plain : ∀ ev, wholeEvent e = some ev → plainEvent ev = true) : JudgedStep c₀ st e st' :=
  ⟨step, fun _ _ => controlled_plain step plain⟩

/-- The steps of a judged run are steps of the rules. -/
theorem steps_of_judged {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st' :=
  runs_step_imp And.left run

/-- The event is about no packet to be judged (`plainEvent`), or is none of the rules' own. -/
def unjudged (e : IpNativeRoutedEv) : Bool :=
  match wholeEvent e with
  | none => true
  | some ev => plainEvent ev

theorem plain_of_unjudged (about : unjudged e = true) : ∀ ev, wholeEvent e = some ev → plainEvent ev = true := by
  intro ev is_
  unfold unjudged at about
  rwa [is_] at about

/-- A run of events about no packet to be judged is one of judged steps. -/
theorem runs_judged {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (about : es.all unjudged = true) : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st' := by
  induction run with
  | nil same => exact .nil same
  | snoc _ step ih =>
    rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at about
    exact (ih about.1).snoc (judgedStep_plain step (plain_of_unjudged about.2))

/-- A record in which every event is accounted for grows by such steps. -/
theorem controlRun_covered {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv}
    (before : AccountedLog c₀ start l st) (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st')
    (covered : ∀ e ∈ es, CoveredEvent c₀ e) : AccountedLog c₀ start (l ++ es) st' := by
  induction run with
  | nil same => subst same; rw [List.append_nil]; exact before
  | @snoc log a b e _ one ih =>
    rw [← List.append_assoc]
    exact .next (ih fun x inside => covered x (List.mem_append_left _ inside)) one.1
      (one.2 (covered e (List.mem_append_right log (List.mem_singleton_self e))) _)

<<<<<<< HEAD
/-- The same over another IPv6 table than the one the run reads, which the run leaves alone. -/
theorem controlRun_judged {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {last : IpEvolvedState}
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es last) (keeps : ∀ e ∈ es, e.PreservesSix)
    (covered : ∀ e ∈ es, CoveredEvent c₀ e) (real : Whole.Six) (held : real.held = st.q.six.held)
    (router : real.defaultRouter = st.q.six.defaultRouter)
    (before : AccountedLog c₀ start l { st with q := { st.q with six := real } }) :
    last.q.six = st.q.six ∧ AccountedLog c₀ start (l ++ es) { last with q := { last.q with six := real } } := by
  induction run with
  | nil same => subst same; exact ⟨rfl, by rw [List.append_nil]; exact before⟩
  | @snoc log a b e _ one ih =>
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨same, runs⟩ := ih (fun x inside => keeps x (List.mem_append_left _ inside))
      (fun x inside => covered x (List.mem_append_left _ inside))
    have held' := held.trans (congrArg Whole.Six.held same.symm)
    have router' := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨next, step⟩ := ipNativeRoutedStep_lift_six (keeps e here) held' router' one.1
    rw [← List.append_assoc]
    exact ⟨next.trans same, .next runs step ((one.2 (covered e here) _).withSix real held' router')⟩
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
/-- The same over another IPv6 table than the one the run reads, which the run leaves alone. -/
theorem controlRun_judged {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {last : IpEvolvedState}
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es last) (keeps : ∀ e ∈ es, e.PreservesSix)
    (covered : ∀ e ∈ es, CoveredEvent c₀ e) (real : Whole.Six) (held : real.held = st.q.six.held)
    (router : real.defaultRouter = st.q.six.defaultRouter)
    (before : ControlRun c₀ start l { st with q := { st.q with six := real } }) :
    last.q.six = st.q.six ∧ ControlRun c₀ start (l ++ es) { last with q := { last.q with six := real } } := by
  induction run with
  | nil same => subst same; exact ⟨rfl, by rw [List.append_nil]; exact before⟩
  | @snoc log a b e _ one ih =>
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨same, runs⟩ := ih (fun x inside => keeps x (List.mem_append_left _ inside))
      (fun x inside => covered x (List.mem_append_left _ inside))
    have held' := held.trans (congrArg Whole.Six.held same.symm)
    have router' := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨next, step⟩ := ipNativeRoutedStep_lift_six (keeps e here) held' router' one.1
    obtain ⟨explained, routed, arrived⟩ := (one.2 (covered e here) (errors4 (l ++ log))).withSix real held' router'
    rw [← List.append_assoc]
    exact ⟨next.trans same, .next runs step explained routed arrived⟩

#print axioms Accounted.withSix
#print axioms controlRun_covered
#print axioms controlRun_judged
=======
#print axioms controlRun_covered
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))

end StackGlue.Poll
