import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.CachedRoutes
import IpLayer.Top.Runs.Places

/-! # Which event learns an IPv4 route

One that takes a Redirect does, and one that sends a packet by the rule that leaves a route for it (`leavesRoute`). Every other
event leaves the host no IPv4 route that it had not (`ipNativeRoutedStep_route4`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {q q' : Whole.State} {ev : Whole.Ev}

/-- No IPv4 packet of `came` is a Redirect. -/
def Plain4 (came : List Whole.Below) : Prop := ∀ p link, .input (.ipv4 p link) ∈ came → ¬ IsRedirect4 p

theorem isRedirect4_of_payload {p : List UInt8} (icmp : v4Protocol p = 1) (first : byteAt (payload4 p) 0 = 5) : IsRedirect4 p := by
  refine ⟨icmp, (byteAt_payload4 (Nat.pos_of_ne_zero fun none_ => ?_)).symm.trans first⟩
  rw [List.length_eq_zero_iff.mp none_] at first
  cases first

/-- `q'` has no IPv4 route that `q` had not. -/
def NoNewRoute4 (q q' : Whole.State) : Prop := ∀ e ∈ q'.paths.routes, e.key.ipv6 = false → e ∈ q.paths.routes

/-- The host event sends a packet, or takes advice of a router from the layer above. -/
def leavesRoute : Whole.Ev → Bool
  | .send4 .. | .send6 .. | .out .. | .advice .. => true
  | _ => false

/-- The host event answers an ICMPv4 message, that came whole or in fragments. -/
def AnswersControl4 : Whole.Ev → Prop
  | .icmp4 .. | .completeReasmIcmp4 .. => True
  | _ => False

/-- The Redirect that the event takes, as the packet it came in or was put together to. -/
def IpNativeRoutedEv.redirect4 : IpNativeRoutedEv → Option (List UInt8)
  | .routedRedirect4 _ _ p .. => some p
  | _ => none

/-- A native event takes no Redirect. -/
def TakesNoRedirect (c₀ : Config) (ev : IpNativeRoutedEv) : Prop := Plain4 (ipNativeRoutedTakes c₀ ev)

variable {cfg wide : HostConfig} {c₀ : Config} {st st' : IpEvolvedState}

/-- The event sends a packet by the rule that leaves a route for it, or takes advice of a router. -/
def IpNativeRoutedEv.leavesRoute : IpNativeRoutedEv → Bool
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) => IpLayerTop.leavesRoute ev
  | _ => false

theorem routedWrap4_routing {ev : Whole.Ev} {now : Nat} {address : TakenAddress} {sg : Option U32}
    {redir : Option (U32 × U32 × U8 × U32)} (step : IpEvolvedStep c₀ st (.routedWrap4 ev now address sg redir) st') :
    SameRouting st.q.paths st'.q.paths := by
  obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, sent, rfl⟩, rfl⟩, rfl⟩ := step
  obtain ⟨-, _, ⟨_, -, _, ⟨-, -, cached, -⟩, -⟩, -, -, -, rfl⟩ := sent
  exact ⟨rfl, cached.1⟩

theorem routedWrap6_routing {ev : Whole.Ev} {now : Nat} {address : TakenAddress} {sg : Option U128}
    (step : IpEvolvedStep c₀ st (.routedWrap6 ev now address sg) st') : SameRouting st.q.paths st'.q.paths := by
  obtain ⟨_, _, frame, _, rfl, -, -, -, ⟨_, sent, rfl⟩, rfl⟩ := step
  obtain ⟨-, -, -, -, -, _, _, sent, rfl⟩ := sent
  rcases sent with ⟨none_, -⟩ | ⟨_, -, -, hands, -⟩ | ⟨-, -, _, _, _, _, parts, -, -, -, count, each, -⟩
  · cases none_
  · exact ⟨rfl, hands.2.1.1⟩
  · obtain ⟨part, rfl⟩ := List.length_eq_one_iff.mp count.symm
    exact ⟨rfl, (each (part, frame) (.head _)).2.2.2.1.1⟩

private theorem wholeStep_route4 (answers : ¬ AnswersControl4 ev) (quiet : leavesRoute ev = false)
    (step : Whole.Step cfg ipChoices q ev q') : NoNewRoute4 q q' := by
  intro e member _
  rcases wholeStep_routes step with caches | same
  · cases ev with
    | send4 | send6 | out => cases quiet
    | icmp4 | completeReasmIcmp4 => exact absurd trivial answers
    | _ => exact caches.elim
  · exact same member

private theorem takenStep_route4 (answers : ¬ AnswersControl4 ev) (quiet : leavesRoute ev = false)
    (step : TakenStep wide cfg ipChoices q ev q') : NoNewRoute4 q q' := by
  cases error : hasTakenRule ev with
  | false => exact wholeStep_route4 answers quiet (takenStep_plain error step)
  | true =>
    intro e member _
    rcases takenStep_routes step with caches | same
    · cases ev <;> first | exact caches.elim | cases error
    · exact same member

private theorem ipEvolvedStep_route4 {ev : IpEvolvedEv}
    (answers : ∀ whole address, (IpNativeRoutedEv.evolved ev).rule = some (whole, address) → ¬ AnswersControl4 whole)
    (quiet : (IpNativeRoutedEv.evolved ev).leavesRoute = false) (step : IpEvolvedStep c₀ st ev st') :
    NoNewRoute4 st.q st'.q := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨silent, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
    by_cases settings : ev.Reconfig
    · intro e member _
      cases ev with
      | linkMtu | linkAddress =>
        rcases host with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact member
        · exact (List.mem_filter.mp member).1
      | setGateway4 => exact absurd trivial silent
      | _ => exact settings.elim
    · exact (takenStep_route4 (q := { st.q with sent4 := [] }) (answers _ _ rfl) quiet (host.taken settings) :)
  | routed =>
    obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    exact (wholeStep_route4 (q := { st.q with sent4 := [] }) (answers _ _ rfl) quiet whole :)
  | taken =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
    exact (takenStep_route4 (q := { st.q with sent4 := [] }) (answers _ _ rfl) quiet taken :)
  | routedWrap4 => exact fun _ member _ => (routedWrap4_routing step).routes ▸ member
  | routedWrap6 => exact fun _ member _ => (routedWrap6_routing step).routes ▸ member
  | commit =>
    obtain ⟨fits, rfl⟩ := step
    intro e member _
    simp only [IpCommit.state, redirectRoutes, Option.mem_toList, Option.map_eq_some_iff] at member
    obtain ⟨⟨rs, rd, rt, rg⟩, learned, rfl⟩ := member
    exact List.mem_of_find?_eq_some (fits.inForce rs rd rt rg (Option.filter_eq_some_iff.mp learned).1)
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; exact fun _ member _ => member
    | group => obtain ⟨_, rfl⟩ := step; exact fun _ member _ => member
    | timeout _ ok =>
      obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
      cases ok <;> exact fun _ member _ => member
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact fun _ member _ => member
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, cases⟩ := step
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ member _ => (List.mem_filter.mp member).1

/-- **An event that takes no Redirect and leaves no route for what it sends learns no IPv4 route.** `answers`: an answer to an
ICMPv4 message outside the event of a Redirect leaves the routes. -/
theorem ipNativeRoutedStep_route4 {e : IpNativeRoutedEv} (redirect : e.redirect4 = none)
    (answers : ∀ ev address, e.rule = some (ev, address) → AnswersControl4 ev → st'.q.paths.routes = st.q.paths.routes)
    (quiet : e.leavesRoute = false) (step : IpNativeRoutedStep c₀ st e st') : NoNewRoute4 st.q st'.q := by
  by_cases other : ∀ ev address, e.rule = some (ev, address) → ¬ AnswersControl4 ev
  · cases e with
    | evolved => exact ipEvolvedStep_route4 other quiet step.1
    | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
    | inHost _ ev =>
      obtain ⟨_, _, move, rfl⟩ := step.inside
      by_cases sends : sentTo ev = none
      · have step := move.step
        rw [sizesInside_came sends, (move.arrives sends).1] at step
        exact (takenStep_route4 (q := { st.q with sent4 := [] }) (other _ _ rfl)
          (by have := move.about.resolve_left (absurd sends); cases ev <;> first | rfl | exact absurd rfl this) step :)
      · exact fun _ member _ => congrArg (·.routes) (move.paths sends) ▸ member
    | routedRedirect4 => cases redirect
  · obtain ⟨ev, address, rule, asks⟩ : ∃ ev address, e.rule = some (ev, address) ∧ AnswersControl4 ev := by
      simpa only [not_forall, not_not, exists_prop] using other
    exact fun _ member _ => answers ev address rule asks ▸ member

end IpLayerTop
