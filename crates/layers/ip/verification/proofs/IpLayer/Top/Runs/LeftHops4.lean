import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Admission.RecheckAll
import IpLayer.Top.Runs.Answers4
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Runs.TakenState

/-! # The events that leave the IPv4 messages owed as they are

Of the IPv4 messages owed, such an event may take the first one or some of them away. It makes none, changes the next hop
of none (`Left4`), and keeps the IPv4 addresses, routes and default router. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- The host event may make an IPv4 message, or change the next hop of one. -/
def touchesHops4 : Whole.Ev → Bool
  | .icmp4 .. | .completeReasmIcmp4 .. | .handBack4 .. | .expireReasm4 .. | .setGateway4 .. => true
  | _ => false

/-- The native event may make an IPv4 message, or change the next hop of one. -/
def IpNativeRoutedEv.touchesHops4 : IpNativeRoutedEv → Bool
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) | .inHost _ ev _ => IpLayerTop.touchesHops4 ev
  | .evolved (.setting (.timeout ..)) | .evolved (.setting (.group ..)) | .evolved (.configuredOut ..)
  | .evolved (.configuredOutUnsent ..) | .evolved (.groupOut ..) | .evolved (.groupOutUnsent ..) | .evolved (.configuredReconfig6 ..) => false
  | _ => true

/-- An event that reads a request of the transport's makes no message. -/
theorem touchesHops4_of_request {c₀ : Config} {e : IpNativeRoutedEv} {rq : Whole.SendRequest}
    (above : ipNativeRoutedAbove c₀ e = [.request rq]) : [e].any (·.touchesHops4) = false := by
  rw [List.any_cons, List.any_nil, Bool.or_false]
  cases e with
  | evolved e =>
    cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> first | rfl | cases above
    | setting ev => cases ev <;> first | rfl | cases above
    | _ => first | rfl | cases above
  | inHost _ ev => cases ev <;> first | rfl | cases above
  | _ => cases above

/-- The message is an IPv4 datagram on its way to an IPv4 station. -/
structure Owed4 (f : StackBoundary.Frame) : Prop where
  hop : f.nextHop.length = 4
  long : 20 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 4

/-- Every IPv4 message of `owed'` is one of `owed`, but for the rest of a datagram that has begun to leave. -/
def Left4 (owed owed' : List StackBoundary.Frame) : Prop :=
  ∀ f ∈ owed'.dropWhile laterFragment, Owed4 f → f ∈ owed.dropWhile laterFragment

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}

private theorem revalidated6_left {paths : HostPaths} {begun : Bool} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths begun owed owed') : ∀ f ∈ owed', Owed4 f → f ∈ owed := by
  induction kept with
  | nil => exact fun _ inside _ => inside
  | keep4 _ _ ih => exact fun f inside four => (List.mem_cons.mp inside).elim (· ▸ .head _) fun later => .tail _ (ih f later four)
  | keep6 _ packet _ _ _ ih =>
    refine fun f inside four => (List.mem_cons.mp inside).elim (fun is => ?_) fun later => .tail _ (ih f later four)
    subst is; have := four.version; dsimp only at this; omega
  | drop6 _ _ _ ih => exact fun f inside four => .tail _ (ih f inside four)

/-- The later fragments at the front may go or stay, whatever is left behind them. -/
private theorem Left4.of_parts {owed rest others : List StackBoundary.Frame}
    (front : (rest.map owedWire).Sublist ((owed.takeWhile laterFragment).map owedWire))
    (back : ∀ f ∈ others, Owed4 f → f ∈ owed.dropWhile laterFragment) : Left4 owed (rest ++ others) :=
  fun f inside => back f (behind_front (fun g there => by
    obtain ⟨f, before, same⟩ := List.mem_map.mp (front.subset (List.mem_map_of_mem there))
    exact (laterFragment_bytes (congrArg Prod.fst same.symm)).trans (List.all_eq_true.mp List.all_takeWhile _ before)) inside)

theorem Left4.of_revalidated6 {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : EachOwed (Whole.Revalidated6 cfg paths) owed owed') : Left4 owed owed' := by
  obtain ⟨-, _, _, front, back, rfl⟩ := kept
  exact .of_parts (revalidated6_owedWire front) (revalidated6_left back)

/-- Messages may go from behind those of `before`, if no later one goes. -/
private theorem Left4.without (before : List StackBoundary.Frame) {owed owed' : List StackBoundary.Frame}
    (suffix : owed' <:+ owed) :
    Left4 (before ++ owed) (before ++ owed') := by
  obtain ⟨gone, rfl⟩ := suffix
  intro f inside _
  rw [List.dropWhile_append] at inside ⊢
  split at inside <;> rename_i empty
  · rw [ite_eq_left empty, List.dropWhile_append]
    split
    · exact inside
    · exact List.mem_append_right _ ((List.dropWhile_sublist _).subset inside)
  · rw [ite_eq_right empty]
    exact (List.mem_append.mp inside).elim (List.mem_append_left _) fun last => List.mem_append_right _
        (List.mem_append_right _ last)

/-- What an event about an IPv6 packet makes is an IPv6 packet from an address of the host. -/
theorem takenStep_sends6 (leaves : touchesHops4 ev = false) (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q')
    {f : StackBoundary.Frame} (member : f ∈ owedMadeBy ev) : Sent6 wide f ∨ Sent6 cfg f := by
  cases ev
  case icmp6 =>
    obtain ⟨_, _, _, _, accepted, answer, _⟩ := step
    exact .inl (answer6_held (c := q.cfg6 wide) accepted.1 accepted.2.1 rfl answer f member)
  case completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, accepted, answer, _⟩ := step
    exact .inl (answer6_held (c := q.cfg6 wide) accepted.1 accepted.2.1 rfl answer f member)
  case reject6 =>
    obtain ⟨⟨_, _, sent, shape⟩ | silent, _⟩ := step
    · exact .inr ((reported6_sent (by rfl) rfl shape sent.2) f member)
    · rw [silent.1] at member; cases member
  case handBack6 =>
    obtain ⟨⟨_, _, _, _, _, port, transport, sent, shape⟩ | silent, _⟩ := step
    · exact .inl (reported6_sent (by rfl) rfl shape sent (handBack6_no_size port transport) f member)
    · rw [silent.1] at member; cases member
  case completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, sent, shape⟩ | silent, _⟩ := step
    · exact .inr ((reported6_sent (by rfl) rfl shape sent.2) f member)
    · rw [silent.1] at member; cases member
  case expireReasm6 =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    obtain rfl := Option.mem_toList.mp member
    obtain ⟨_, report, out, x, _, _, sent, rfl, same⟩ := answer
    exact .inl ((reported6_sent (owe := some f) (by rfl) rfl same sent) f member)
  all_goals first | exact (Bool.false_ne_true.symm leaves).elim | exact (List.not_mem_nil member).elim

/-- What an event about an IPv6 packet makes is an IPv6 packet. -/
theorem takenStep_makes6 (leaves : touchesHops4 ev = false) (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q')
    {f : StackBoundary.Frame} (member : f ∈ owedMadeBy ev) : Plain6 f.bytes :=
  (takenStep_sends6 leaves step member).elim (·.toPlain6) (·.toPlain6)

theorem takenStep_left4 (leaves : touchesHops4 ev = false) (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q') :
    Left4 q.owed q'.owed := by
  have added (is : q'.owed = q.owed ++ owedMadeBy ev) : Left4 q.owed q'.owed := by
    rw [is, ← List.takeWhile_append_dropWhile (p := laterFragment) (l := q.owed), List.append_assoc,
      List.takeWhile_append_dropWhile]
    refine .of_parts (.refl _) fun f inside four => (List.mem_append.mp inside).resolve_right fun new => ?_
    have := (takenStep_makes6 leaves step new).version
    have := four.version
    omega
  cases ev with
  | icmp6 | reject6 | handBack6 | completeReasmIcmp6 | completeReasmReject6 | expireReasm6 =>
    refine added ?_
    simp only [TakenStep, Whole.Step] at step
    grind [owedMadeBy, Whole.State.owe]
  | out => rw [takenStep_out_owed step]; exact .without [] (List.suffix_cons ..)
  | outUnsent =>
    obtain ⟨rest, queue, _, rfl⟩ := takenStep_plain rfl step
    rw [queue]; exact .without [] ((List.dropWhile_suffix _).trans (List.suffix_cons ..))
  | outTooBig =>
    obtain ⟨rest, queue, _, _, rfl⟩ := takenStep_plain rfl step
    rw [queue]; exact .without [] ((List.dropWhile_suffix _).trans (List.suffix_cons ..))
  | linkUnreachable =>
    obtain ⟨-, _, -, rfl⟩ := takenStep_plain rfl step
    dsimp only
    rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := q.owed), List.filter_append, List.takeWhile_append_dropWhile]
    exact .of_parts (List.filter_sublist.map _) fun f inside _ => (List.mem_filter.mp inside).1
  | icmp4 | completeReasmIcmp4 | handBack4 | expireReasm4 | setGateway4 => cases leaves
  | refused => rw [Whole.Loses.frame step]; exact fun _ inside _ => inside
  | _ =>
    have same : q'.owed = q.owed := by
      have step := takenStep_plain rfl step
      simp only [Whole.Step, Whole.Aged, Whole.Queued6] at step
      grind
    rw [same]; exact fun _ inside _ => inside

/-- The state has the IPv4 addresses, routes and default router of `st`. -/
structure SameHost4 (st st' : IpEvolvedState) : Prop where
  addresses : st'.addrs4 = st.addrs4
  routes : st'.routes4 = st.routes4
  gateway : st'.gateway4 = st.gateway4

theorem SameHost4.of_q {st : IpEvolvedState} {q : Whole.State} : SameHost4 st { st with q := q } := ⟨rfl, rfl, rfl⟩

theorem SameHost4.after {st : IpEvolvedState} {ev : Whole.Ev} {q : Whole.State} : SameHost4 st (st.after ev q) :=
  ⟨rfl, rfl, rfl⟩

theorem recheck_six_left4 {view : IpAdmissionView} {now : U64} (owed : List StackBoundary.Frame) :
    Left4 owed (recheckAll (view.recheck .V6 now) owed) := by
  intro f' inside four
  obtain ⟨f, member, kept⟩ := recheckAll_behind
      (fun _ _ kept => laterFragment_bytes (congrArg Prod.fst (recheck_six_owedWire kept))) inside
  have bytes : f'.bytes = f.bytes := congrArg Prod.fst (recheck_six_owedWire kept)
  simp only [IpAdmissionView.recheck] at kept
  split at kept
  · exact Option.some.inj kept ▸ member
  · unfold IpAdmissionView.recheck6 at kept
    split at kept
    · rename_i packet
      have := bytes ▸ four.version
      have := packet.2.1
      unfold v6Version at this
      omega
    · cases kept

/-- **An event that touches no IPv4 hop leaves the IPv4 messages owed as they are**, and the host's IPv4 side. -/
theorem ipNativeRoutedStep_left4 {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (leaves : e.touchesHops4 = false) (step : IpNativeRoutedStep c₀ st e st') :
    SameHost4 st st' ∧ Left4 st.q.owed st'.q.owed := by
  cases e with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
      refine ⟨.after, ?_⟩
      by_cases settings : ev.Reconfig
      · cases ev with
        | linkMtu | linkAddress =>
          rcases host with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
          · exact fun _ inside _ => inside
          · exact .of_revalidated6 kept
        | setGateway4 => cases leaves
        | _ => exact settings.elim
      · exact (takenStep_left4 leaves (host.taken settings) :)
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      exact ⟨.after, (takenStep_left4 leaves (takenStep_of_step whole) :)⟩
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      exact ⟨.after, (takenStep_left4 leaves taken :)⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨_, whole, rfl⟩, rfl⟩, rfl⟩ := step
      have left := takenStep_left4 leaves (takenStep_of_step whole)
      exact ⟨.of_q, left⟩
    | routedWrap6 =>
      obtain ⟨_, _, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      have left := takenStep_left4 leaves (takenStep_of_step whole)
      exact ⟨.of_q, left⟩
    | setting ev =>
      cases ev with
      | timeout _ ok =>
        obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
        cases ok <;> exact ⟨⟨rfl, rfl, rfl⟩, fun _ inside _ => inside⟩
      | group => obtain ⟨_, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, fun _ inside _ => inside⟩
      | _ => cases leaves
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, _, rfl⟩ := step
      exact ⟨.of_q, queue ▸ .without [] (List.suffix_cons ..)⟩
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact ⟨.of_q, queue ▸ .without [] ((List.dropWhile_suffix _).trans (List.suffix_cons ..))⟩
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, fun _ inside _ => inside⟩
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, fun _ inside _ => inside⟩
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> exact ⟨.of_q, recheck_six_left4 _⟩
    | _ => cases leaves
  | inHost =>
    obtain ⟨_, _, move, rfl⟩ := step.inside
    refine ⟨.of_q, ?_⟩
    rcases move.first.cases with ⟨same, none_⟩ | ⟨⟨_, _, rfl⟩, older, f, frames, newer, queue, -, same, behind⟩
    · rw [none_, List.append_nil]
      exact same ▸ (takenStep_left4 leaves move.step :)
    · rw [queue, behind, ← (List.cons.inj (same.symm.trans (takenStep_out_owed move.step))).2, List.append_assoc]
      exact .without older (List.suffix_append ..)
  | _ => cases leaves

end IpLayerTop
