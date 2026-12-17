import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Entry
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages

/-! Rfc-form routed arrival observations and the whole IPv4 Redirect branch. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact arrival clause over
`ipNativeRoutedRfc` and `IpNativeRoutedRel`, including `Hands`, `HeldThen`,
`refused`, `LeftOwed` control-only drops, `r.At`, and `OnTime`. -/
def IpNativeRoutedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeRoutedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
        Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

theorem kept_native_routed_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l es : List IpNativeRoutedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipNativeRoutedBelow c₀) = _
    have hkb : l.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipNativeRoutedAbove c₀) = _
    have hka : l.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipNativeRoutedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipNativeRoutedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

/-- The reached native prepare call can service an arrival's pending owed
frame, after the native release call when the link is holding it back. -/
theorem ipNativeRoutedAt_waiting_of_leftOwed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (left : LeftOwed (ipMem R MB) s.host (callNow now)) :
    OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now := by
  have openOwes {state : StackDriven.IpState R MB}
      (related : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 state l h st)
      (hostEq : state.host = s.host)
      (deadline : state.deferred_at = core.num.U64.MAX) (retry : state.retry = none) :
      OwesPrepare (ipTakes R MB) state now := by
    obtain ⟨out, s3, st1, st2, trace, stages⟩ := ipNativeRoutedAt_prepare_stages now related
      (by rw [hostEq]; exact noStale) (by rw [hostEq]; exact clock)
    have owedAtStart := stages.owed_of_left (by rw [hostEq]; exact left)
    obtain ⟨extra, append, _⟩ := stages.owed_extra
    have owedAtEnd : st2.q.owed ≠ [] := by
      intro empty
      rw [append] at empty
      exact owedAtStart (List.append_eq_nil_iff.mp empty).1
    have hasOut := stages.some_of_owed deadline retry owedAtEnd
    cases out with
    | none => cases hasOut
    | some hdr => exact ⟨hdr, s3, stages.prep_ok⟩
  by_cases openLink : s.deferred_at = core.num.U64.MAX ∧ s.retry = none
  · exact Or.inl (openOwes atSt rfl openLink.1 openLink.2)
  · let cleared := { s with deferred_at := core.num.U64.MAX, retry := none }
    have inv : IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 st.groups4 st.groups6 cleared st.q :=
      { atSt.inv with pmax := atSt.inv.pmax.frame rfl rfl rfl
                      routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩ }
    have related : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 cleared l h st :=
      { atSt with inv := inv }
    exact Or.inr ⟨cleared, IpEffect.ip_unblocked_effect (ipMem R MB) s,
      openOwes related rfl rfl rfl⟩

/-- Append the exact untimed routed receive for a native no-output IPv4
arrival that leaves the whole IP state unchanged. -/
theorem ipNativeRoutedAt_arrive_v4_no_output
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s))
    (step : IpNativeRoutedStep c₀ st
      (.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))) st) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := r.clock l now
  let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have initRuns {es endState} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ es) endState) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) endState :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  let ev : IpNativeRoutedEv := .evolved (.normal (.recv4 (wire p.val) (castOf link) .none))
  have runs := atSt.runs.snoc step
  have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_native_routed_append (initRuns runs) atSt.kept
      (by simp [ev, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
        Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, b, ipNativeRoutedUp, ipEvolvedUp, ups, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, b, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps])
  have atTime : r.At t [ev] := by
    intro x hx time atTime
    simp only [List.mem_singleton] at hx
    subst x
    cases atTime
  have related : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ [ev]) (h ++ [.below b]) :=
    ⟨c, e4, e6, r4, r6, st, { atSt with
      runs := runs
      kept := kept
      now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩
  exact ⟨.Done, s, run, trivial, Or.inl ⟨[ev], fun _ => related, atTime,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k value mem _ => atSt.inv.sound k value mem)
      (initRuns runs) atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime,
    (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

end StackGlue.Poll
