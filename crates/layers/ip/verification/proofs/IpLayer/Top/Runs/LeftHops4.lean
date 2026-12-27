import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Runs.Answers4
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Runs.TakenState

/-! # The events that leave the IPv4 messages owed as they are

Of the IPv4 messages owed, such an event may take the first one or some of them away. It makes none, changes no next
hop, and keeps the IPv4 addresses, routes and default router. -/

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
  | .evolved (.routedWrap6 ev ..) => IpLayerTop.touchesHops4 ev
  | .evolved (.setting (.timeout ..)) | .evolved (.configuredOut ..) | .evolved (.configuredOutUnsent ..)
  | .evolved (.configuredReconfig6 ..) => false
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
  | _ => cases above

/-- The message is an IPv4 datagram on its way to an IPv4 station. -/
structure Owed4 (f : StackBoundary.Frame) : Prop where
  hop : f.nextHop.length = 4
  long : 20 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 4

/-- Every IPv4 message of `owed'` is one of `owed`. -/
def Left4 (owed owed' : List StackBoundary.Frame) : Prop := ∀ f ∈ owed', Owed4 f → f ∈ owed

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}

theorem Left4.of_revalidated6 {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths owed owed') : Left4 owed owed' := by
  induction kept with
  | nil => exact fun _ inside _ => inside
  | keep4 _ _ ih => exact fun f inside four => (List.mem_cons.mp inside).elim (· ▸ .head _) fun later => .tail _ (ih f later four)
  | keep6 _ packet _ _ _ ih =>
    refine fun f inside four => (List.mem_cons.mp inside).elim (fun is => ?_) fun later => .tail _ (ih f later four)
    subst is; have := four.version; dsimp only at this; omega
  | drop6 _ _ _ ih => exact fun f inside four => .tail _ (ih f inside four)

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
    · exact .inr (reported6_sent (by rfl) rfl shape sent.2 f member)
    · rw [silent.1] at member; cases member
  case handBack6 =>
    obtain ⟨⟨_, _, _, _, _, _, _, sent, shape⟩ | silent, _⟩ := step
    · exact .inl (reported6_sent (by rfl) rfl shape sent f member)
    · rw [silent.1] at member; cases member
  case completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, sent, shape⟩ | silent, _⟩ := step
    · exact .inr (reported6_sent (by rfl) rfl shape sent.2 f member)
    · rw [silent.1] at member; cases member
  case expireReasm6 =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    obtain rfl := Option.mem_toList.mp member
    obtain ⟨_, report, out, x, _, _, sent, rfl, same⟩ := answer
    exact .inl (reported6_sent (owe := some f) (by rfl) rfl same sent f member)
  all_goals first | exact (Bool.false_ne_true.symm leaves).elim | exact (List.not_mem_nil member).elim

/-- What an event about an IPv6 packet makes is an IPv6 packet. -/
theorem takenStep_makes6 (leaves : touchesHops4 ev = false) (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q')
    {f : StackBoundary.Frame} (member : f ∈ owedMadeBy ev) : Plain6 f.bytes :=
  (takenStep_sends6 leaves step member).elim (·.toPlain6) (·.toPlain6)

theorem takenStep_left4 (leaves : touchesHops4 ev = false) (step : TakenStep wide cfg IpLayerHost.ipChoices q ev q') :
    Left4 q.owed q'.owed := by
  have added (is : q'.owed = q.owed ++ owedMadeBy ev) : Left4 q.owed q'.owed := by
    intro f inside four
    rw [is] at inside
    refine (List.mem_append.mp inside).resolve_right fun new => ?_
    have := (takenStep_makes6 leaves step new).version
    have := four.version
    omega
  cases ev with
  | icmp6 | reject6 | handBack6 | completeReasmIcmp6 | completeReasmReject6 | expireReasm6 =>
    refine added ?_
    simp only [TakenStep, Whole.Step] at step
    grind [owedMadeBy, Whole.State.owe]
  | out =>
    obtain ⟨rest, _, queue, _, _, _, _, after⟩ := takenStep_plain rfl step
    have same : q'.owed = rest := by
      split at after
      · subst after; rfl
      · obtain ⟨_, _, _, rfl⟩ := after; rfl
    rw [same, queue]; exact fun _ inside _ => .tail _ inside
  | outUnsent => obtain ⟨rest, queue, _, rfl⟩ := takenStep_plain rfl step; rw [queue]; exact fun _ inside _ => .tail _ inside
  | outTooBig => obtain ⟨rest, queue, _, _, rfl⟩ := takenStep_plain rfl step; rw [queue]; exact fun _ inside _ => .tail _ inside
  | linkUnreachable => obtain ⟨_, _, rfl⟩ := takenStep_plain rfl step; exact fun _ inside _ => (List.mem_filter.mp inside).1
  | icmp4 | completeReasmIcmp4 | handBack4 | expireReasm4 | setGateway4 => cases leaves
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
    Left4 owed (owed.filterMap (view.recheck .V6 now)) := by
  intro f' inside four
  obtain ⟨f, member, kept⟩ := List.mem_filterMap.mp inside
  simp only [IpAdmissionView.recheck] at kept
  split at kept
  · exact Option.some.inj kept ▸ member
  · unfold IpAdmissionView.recheck6 at kept
    split at kept
    · rename_i packet
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
      have := four.version
      have := packet.2.1
      unfold v6Version at this
      dsimp only at *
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
      obtain ⟨⟨_, _, ⟨⟨_, host, rfl⟩, -⟩, rfl⟩, -⟩ := step
      refine ⟨.after, ?_⟩
      by_cases settings : ev.Reconfig
      · cases ev with
        | linkMtu | linkAddress =>
          rcases host with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
          · exact fun _ inside _ => inside
          · exact .of_revalidated6 kept
        | setGateway4 => cases leaves
        | _ => exact settings.elim
      · exact (takenStep_left4 leaves (takenStep_self.2 ((hostStep_iff settings).1 host)) :)
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩ := step
      exact ⟨.after, (takenStep_left4 leaves (takenStep_self.2 whole) :)⟩
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, taken, rfl⟩, -⟩, rfl⟩ := step
      exact ⟨.after, (takenStep_left4 leaves taken :)⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩, rfl⟩ := step
      have left := takenStep_left4 leaves (takenStep_self.2 whole)
      exact ⟨.of_q, left⟩
    | routedWrap6 =>
      obtain ⟨_, _, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      have left := takenStep_left4 leaves (takenStep_self.2 whole)
      exact ⟨.of_q, left⟩
    | setting ev =>
      cases ev with
      | timeout _ ok =>
        obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
        cases ok <;> exact ⟨⟨rfl, rfl, rfl⟩, fun _ inside _ => inside⟩
      | _ => cases leaves
    | configuredOut => obtain ⟨_, queue, _, _, _, rfl⟩ := step; exact ⟨.of_q, queue ▸ fun _ inside _ => .tail _ inside⟩
    | configuredOutUnsent => obtain ⟨_, queue, _, _, rfl⟩ := step; exact ⟨.of_q, queue ▸ fun _ inside _ => .tail _ inside⟩
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> exact ⟨.of_q, recheck_six_left4 _⟩
    | _ => cases leaves
  | _ => cases leaves

end IpLayerTop
