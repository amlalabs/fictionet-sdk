import IpLayer.Top.Form.RunsBeside
import StackProofs.Top.Glue.PollControlOther
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared
import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps

/-! # Steps of IP's record in which every event about a covered IPv6 packet is accounted for

`JudgedStep c₀ st e st'`: a step of the rules, and what `ControlRun` asks of it, when the packet the
event judges is `Covered6`. A record grows by such steps and stays a `ControlRun`.

`Covered6` names the packets the lemmas do not cover:

* One with an AH or ESP header that ends in silence, when its options break no limit.
* On a link with an MTU below 1280, a fragment to a group that ends in silence, whatever the reason, with
  data that a packet of 1500 octets has room for and its Fragment header in the first 128 octets.
* A packet that a reassembly makes and that ends in silence, whose own headers lead to a Fragment header with
  an offset or more fragments to come. One with an atomic Fragment header is covered. -/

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
  | .completeReasm6 _ full .. | .completeReasmIcmp6 _ _ full .. | .completeReasmReject6 _ _ full .. => some full
  | _ => none

/-- The event leaves the packet it judges in silence. -/
def silent6 : Whole.Ev → Bool
  | .recv6 _ _ .none | .completeReasm6 _ _ _ .none => true
  | _ => false

/-- The IPv6 packet `p` has no AH or ESP header that ends the reading of its headers, or its options break a limit, and it
is no fragment that a slot of a small link may have no room for. -/
structure SilentCovered6 (c₀ : Config) (p : List UInt8) : Prop where
  read : ipv6OptionLimitAt Ipv6Walk.C 8 p = none → ∀ protocol position, (ipv6Walk Ipv6Walk.C p).result ≠ .ok (.ipsec protocol position)
  whole : ipv6OptionLimitAt Ipv6Walk.C 8 p = none → ∀ position, ¬ Ipv6HasError Ipv6Walk.C p (.ipsecMalformed position)
  room : c₀.mtu.val < 1280 → multicast6 (destination6 p) = true → ∀ position field,
    walked (hostOf c₀ [] [] [] []) p = .fragment position field →
      (piece6 p (limit6 p) position).bytes = [] ∨ 128 < position ∨
        1500 < 40 + (piece6 p (limit6 p) position).finish

/-- The lemmas for the events of an IPv6 packet cover the packet `ev` judges. -/
structure Covered6 (c₀ : Config) (ev : Whole.Ev) (p : List UInt8) : Prop where
  silent : silent6 ev = true → SilentCovered6 c₀ p
  whole : ∀ k group, ev = .completeReasm6 k p group .none → ∀ position field,
    walked (hostOf c₀ [] [] [] []) p ≠ .fragment position field

/-- The event judges no IPv6 packet, or one that is covered. -/
def CoveredEvent (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev p, wholeEvent e = some ev → judged6 ev = some p → Covered6 c₀ ev p

/-- A step of the rules, with all that `ControlRun` asks of it when its packet is covered. -/
def JudgedStep (c₀ : Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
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

/-- An event that shows nothing below and above, and takes no reassembly away, is about no packet to be
judged. -/
theorem plainEvent_of_silent {H : Whole.Hosts} {ev : Whole.Ev} (below : (Whole.whole H ipChoices).below ev = [])
    (above : (Whole.whole H ipChoices).above ev = []) (stay : IpLayerRuns.removes ev = none) :
    plainEvent ev = true := by
  cases ev <;> first
    | rfl
    | (cases below; done)
    | (cases above; done)
    | cases stay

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
    (before : ControlRun c₀ start l st) (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st')
    (covered : ∀ e ∈ es, CoveredEvent c₀ e) : ControlRun c₀ start (l ++ es) st' := by
  induction run with
  | nil same => subst same; rw [List.append_nil]; exact before
  | @snoc log a b e _ one ih =>
    obtain ⟨explained, routed, arrived⟩ :=
      one.2 (covered e (List.mem_append_right log (List.mem_singleton_self e))) (errors4 (l ++ log))
    rw [← List.append_assoc]
    exact .next (ih fun x inside => covered x (List.mem_append_left _ inside)) one.1 explained routed arrived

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

end StackGlue.Poll
