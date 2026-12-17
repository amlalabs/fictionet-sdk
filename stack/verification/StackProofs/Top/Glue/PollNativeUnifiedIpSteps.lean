import StackProofs.Top.Glue.PollNativeUnifiedIpBase

open Aeneas Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

/-- Predicate characterizing `IpNativeRoutedEv` events that do not rewrite `q.six`. -/
def IpNativeRoutedEv.PreservesSix : IpNativeRoutedEv → Prop
  | .evolved ev => ev.PreservesSix
  | .orderedExpire4 .. => True
  | .routedRedirect4 .. => True
  | .timed .. => True

/-- Lift a single `q.six`-preserving `IpNativeRoutedStep` across any `realSix`
sharing `held` and `defaultRouter`. -/
theorem ipNativeRoutedStep_lift_six
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpNativeRoutedEv} {realSix : Whole.Six}
    (hPres : ev.PreservesSix)
    (hHeld : realSix.held = st.q.six.held)
    (hDef : realSix.defaultRouter = st.q.six.defaultRouter)
    (hStep : IpNativeRoutedStep c₀ st ev st') :
    st'.q.six = st.q.six ∧
      IpNativeRoutedStep c₀
        { st with q := { st.q with six := realSix } }
        ev
        { st' with q := { st'.q with six := realSix } } := by
  have hHc := IpEvolvedState.hostConfig_withSix c₀ st realSix hHeld hDef
  cases ev with
  | evolved e =>
    obtain ⟨six, lifted⟩ := ipNativeEvolvedStep_lift_six hPres hHeld hDef hStep.1
    exact ⟨six, lifted, hStep.2⟩
  | orderedExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, rfl⟩ := hStep
    refine ⟨rfl, r, hmem, hk4, htime, hunf, ?_, rfl⟩
    have quiet (z : Zero) := IpEvolvedState.quietEnd4_congr hHc rfl rfl rfl rfl rfl now z
    simpa only [hHc, quiet] using hbody
  | routedRedirect4 now k p link act sg taken =>
    cases k with
    | none =>
      obtain ⟨hp1, hacc, hsr, hrecv, hsg, paths', owed', hans, hrer, hv6, rfl⟩ := hStep
      refine ⟨rfl, hp1, ?_, hsr, ?_, hsg, paths', owed', hans.withSix hHeld hHc, hrer.withSix hHc, hv6, rfl⟩
      all_goals rwa [hHc]
    | some k0 =>
      obtain ⟨r, n, z, body, code, paths', owed', hmem, hkv4, hfin, hfits, hreasm, hecn,
        hfull, hlg, hp1, hacc, hrecv, hsg, hans, hrer, hv6, rfl⟩ := hStep
      refine ⟨rfl, r, n, z, body, code, paths', owed', hmem, hkv4, hfin, ?_, hreasm, hecn,
        hfull, hlg, hp1, ?_, ?_, hsg, hans.withSix hHeld hHc, hrer.withSix hHc, hv6, rfl⟩
      all_goals rwa [hHc]
  | timed ev =>
    cases ev with
    | set _ => cases hStep; exact ⟨rfl, rfl⟩
    | closed _ => obtain ⟨gone, rfl⟩ := hStep; exact ⟨rfl, gone, rfl⟩
    | own ev lookup address sg4 sg6 =>
      obtain ⟨⟨k, about⟩, ⟨clock, names⟩, taking, route4, route6, q', taken, rfl⟩ := hStep
      have hFor : IpEvolvedState.hostConfigFor c₀ { st with q := { st.q with six := realSix } } ev =
          st.hostConfigFor c₀ ev := IpEvolvedState.hostConfigFor_congr hHc rfl rfl rfl ev
      obtain ⟨six, lifted⟩ := takenStep_lift_six taken realSix
      refine ⟨six, ⟨k, about⟩,
        ⟨clock, (IpEvolvedState.namesEnd4_congr hHc rfl rfl rfl rfl rfl ev lookup address sg4).mpr names⟩, ⟨taking.v4, fun a named => ?_, taking.source⟩, route4, route6,
        { q' with six := realSix }, by rw [hFor]; exact lifted, rfl⟩
      obtain ⟨takes, free⟩ := taking.v6 a named
      refine ⟨?_, by rw [hHc]; exact free⟩
      unfold IpEvolvedState.takes6 at takes ⊢
      rw [hHeld]; exact takes

/-- Lift a finite run of `q.six`-preserving `IpNativeRoutedStep` events across
any `realSix` sharing `held` and `defaultRouter`. -/
theorem ipNativeRoutedRuns_lift_six
    {c₀ : Config}
    {st st' : IpEvolvedState} {es : List IpNativeRoutedEv} {realSix : Whole.Six}
    (hPres : ∀ e ∈ es, e.PreservesSix)
    (hHeld : realSix.held = st.q.six.held)
    (hDef : realSix.defaultRouter = st.q.six.defaultRouter)
    (hRuns : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') :
    st'.q.six = st.q.six ∧
      Machines.Rfc.Runs (· = { st with q := { st.q with six := realSix } })
        (IpNativeRoutedStep c₀) es { st' with q := { st'.q with six := realSix } } := by
  induction hRuns with
  | nil hi => subst hi; exact ⟨rfl, .nil rfl⟩
  | @snoc pre s1 s2 e hpre hs ih =>
    obtain ⟨hs1Six, hpre'⟩ := ih (fun x hx => hPres x (List.mem_append_left _ hx))
    obtain ⟨hs2Six, hs'⟩ := ipNativeRoutedStep_lift_six
      (hPres e (List.mem_append_right _ (by simp)))
      (hHeld.trans (congrArg Whole.Six.held hs1Six.symm))
      (hDef.trans (congrArg Whole.Six.defaultRouter hs1Six.symm)) hs
    exact ⟨hs2Six.trans hs1Six, hpre'.snoc hs'⟩

#print axioms ipNativeRoutedStep_lift_six
#print axioms ipNativeRoutedRuns_lift_six

end StackGlue.Poll
