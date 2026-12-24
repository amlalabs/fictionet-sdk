import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollAnyIpV6ArrivalFragment
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Held
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Recording closed native reassembly continuations on the capacity-bearing state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The exact observations of a routed packet suffix after entering reassembly. -/
structure UnifiedFragmentSuffix (c₀ : Config) (h xs : List IpEv) (es : List IpNativeRoutedEv) : Prop where
  six : ∀ e ∈ es, e.PreservesSix
  below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs
  above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs
  up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀))
  down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))

/-- Close the relative fragment history on the native capacity-bearing state,
keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.close_v6_fragment_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    {s' : StackDriven.IpState R MB} {q' : Whole.State} {es : List IpNativeRoutedEv} {xs : List IpEv}
    (run : Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 })
      (IpNativeRoutedStep c₀) es { st with q := q' })
    (shows : UnifiedFragmentSuffix c₀ h xs es)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6) q')
    (six : s'.host.six = s.host.six) (limits : s'.host.address_limits = s.host.address_limits)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (t : Nat) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (reached : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (sync : (q'.aged = s'.host.now.val ∧
      s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨ s'.host.now.val = t) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ extra, IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ (es ++ extra)) (h ++ xs) ∧
      r.At t (es ++ extra) ∧ OnTime r l (es ++ extra) t t := by
  intro r
  have close {out : Whole.State} {log : List IpNativeRoutedEv}
      (ran : Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 })
        (IpNativeRoutedStep c₀) log { st with q := out })
      (obs : UnifiedFragmentSuffix c₀ h xs log)
      (live : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6) out)
      (paths : out.paths.routes = st.q.paths.routes)
      (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) out.reasm)
      (clock : s'.host.now.val = r.latest (l ++ log)) (aged : out.aged = s'.host.now.val)
      (atTime : r.At t log) :
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ log) (h ++ xs) ∧
        OnTime r l log t t := by
    have result := atSt.of_routed_shadow_suffix ran obs.six live six limits redirect paths reasm
      clock aged obs.below obs.above obs.up obs.down
    exact ⟨⟨⟨c, e4, e6, r4, r6, _, result⟩,
        htail.append (fun e he => ipEvQuiet_of_preservesSix (obs.six e he))⟩,
      ipNativeRouted_onTime_of_runs atSt.runsInit (fun k entry member _ => atSt.inv.shadowRouted.sound k entry member)
        result.runsInit live.heldNone
        (fun f member => by rw [← atSt.mtu_eq_base]; exact live.owedWire f member) atTime⟩
  rcases sync with ⟨aged, clock⟩ | nowT
  · obtain ⟨rel, onTime⟩ := close run shows inv routes entries clock aged timed
    exact ⟨[], by simpa only [List.append_nil] using rel,
      by simpa only [List.append_nil] using timed, by simpa only [List.append_nil] using onTime⟩
  · obtain ⟨k4, k6, aged, step, live, read⟩ := inv.age_step s'.host.now.val inv.agedLe le_rfl
    let age : IpNativeRoutedEv := .evolved (.normal (.age s'.host.now.val k4 k6))
    have config : ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]
      exact hostsOfConfig_now atSt.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv.loopback inv.timeout4
    have ageStep : IpNativeRoutedStep c₀ { st with q := q' } age { st with q := aged } := by
      refine ⟨(IpEvolvedStep.normal id aged (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (({ st with q := q' } : IpEvolvedState).hostConfig c₀) ipChoices q' _ aged
      rwa [config]
    have atTime : r.At t (es ++ [age]) := by
      intro e member stamp time
      rcases List.mem_append.mp member with old | new
      · exact timed e old stamp time
      · rw [List.mem_singleton.mp new] at time
        exact (Option.some.inj time).symm.trans nowT
    have clock : s'.host.now.val = r.latest (l ++ (es ++ [age])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl]
      exact (Nat.max_eq_right reached).symm
    have obs : UnifiedFragmentSuffix c₀ h xs (es ++ [age]) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e member
        rcases List.mem_append.mp member with old | new
        · exact shows.six e old
        · obtain rfl := List.mem_singleton.mp new
          simp [age, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
      · rw [List.flatMap_append, show [age].flatMap (ipNativeRoutedBelow c₀) = [] from rfl, List.append_nil]
        exact shows.below
      · rw [List.flatMap_append, show [age].flatMap (ipNativeRoutedAbove c₀) = [] from rfl, List.append_nil]
        exact shows.above
      · rw [List.flatMap_append, show [age].flatMap (ipNativeRoutedUp c₀) = [] from rfl, List.append_nil]
        exact shows.up
      · rw [List.flatMap_append, show [age].flatMap (ipNativeRoutedDown c₀) = [] from rfl, List.append_nil]
        exact shows.down
    obtain ⟨rel, onTime⟩ := close (run.snoc ageStep) obs live
      (by rw [read]; exact routes) (by rw [read]; exact entries) clock (by rw [read]) atTime
    exact ⟨[age], rel, atTime, onTime⟩

/-- Close the relative fragment history on the native capacity-bearing state,
ageing the model only when the exact native clock requires it. -/
theorem IpNativeUnifiedAt.close_v6_fragment
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {s' : StackDriven.IpState R MB} {q' : Whole.State} {es : List IpNativeRoutedEv} {xs : List IpEv}
    (run : Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 })
      (IpNativeRoutedStep c₀) es { st with q := q' })
    (shows : UnifiedFragmentSuffix c₀ h xs es)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6) q')
    (six : s'.host.six = s.host.six) (limits : s'.host.address_limits = s.host.address_limits)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (t : Nat) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (reached : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (sync : (q'.aged = s'.host.now.val ∧
      s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨ s'.host.now.val = t) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ extra, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ (es ++ extra)) (h ++ xs) ∧
      r.At t (es ++ extra) ∧ OnTime r l (es ++ extra) t t := by
  obtain ⟨extra, rel, atTime, onTime⟩ :=
    atSt.close_v6_fragment_quiet .refl run shows inv six limits redirect routes entries t timed reached sync
  exact ⟨extra, rel.1, atTime, onTime⟩

#print axioms IpNativeUnifiedAt.close_v6_fragment_quiet
#print axioms IpNativeUnifiedAt.close_v6_fragment

end StackGlue.Poll
