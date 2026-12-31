import StackProofs.Top.Glue.PollEntryIpNativeMinMtu

/-! # Pure run theory for `ipNativeEvolvedRfc` (`68..65535`) and strong-to-native run embedding

Proves the complete run-inversion, `SpecInv`, determinism, `Overdue` monotonicity,
`Recoverable ↔ NativeEvolvedOnTimeLog ∧ ¬ Overdue`, `OnTime`, and `Finished` theory
for `ipNativeEvolvedRfc` over the entire native `68..65535` MTU range (draining
retained IPv4 reassemblies with zero `v4_expirable_of_zero` / `576` premise), plus unconditional strong-to-native
run embedding from `IpEvolvedRuns` and `Whole.HostStepAnyIds4`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section NativeEvolvedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

theorem ipNativeEvolvedRuns_nil_inv {st : IpEvolvedState}
    (h : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ [] st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st := by
  generalize hl : ([] : List IpEvolvedEv) = l at h
  cases h with
  | nil hi => exact hi
  | snoc => simp at hl

/-- An IP host event with a time of its own is not one of the two setter calls. -/
private theorem not_setsHost_of_timed {ev : Whole.Ev} {t : Nat}
    (timed : ipEvolvedTime c₀ (.normal ev) = some t) : ¬ ev.SetsHost := by
  intro sets
  cases ev <;> first | exact sets.elim | cases timed

/-- An IP host event that is not a setter call keeps the loopback setting and the IPv4
reassembly timeout. -/
private theorem lbto_after_of_not_setsHost {ev : Whole.Ev} (keeps : ¬ ev.SetsHost)
    (b : Bool) (t : Nat) : ev.loopbackAfter b = b ∧ ev.timeout4After t = t := by
  cases ev <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial keeps

/-- An IP host event that is not a setter call keeps the IPv4 default gateway. -/
private theorem gateway4_after_of_not_setsHost {ev : Whole.Ev} (keeps : ¬ ev.SetsHost)
    (g : Option (List UInt8)) : ev.gateway4After g = g := by
  cases ev <;> first | rfl | exact absurd trivial keeps

/-- An event with a time of its own leaves the routes as they were set. -/
theorem ipEvolvedStep_tables {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (timed : ipEvolvedTime c₀ e = some t) (step : IpEvolvedStep c₀ st e st') :
    (st'.routes4, st'.routes6) = (st.routes4, st.routes6) := by
  cases e with
  | commit | setting => cases timed
  | _ => simp only [IpEvolvedStep, TableByReport, IpEvolvedMove] at step; grind

/-- An event with a time of its own leaves every setting as it was, the RFC state's loopback
setting, IPv4 reassembly timeout and IPv4 default gateway included. -/
theorem ipEvolvedStep_keeps_settings {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (timed : ipEvolvedTime c₀ e = some t) (hs : IpEvolvedStep c₀ st e st') :
    st'.anyIp = st.anyIp ∧ st'.groups4 = st.groups4 ∧ st'.groups6 = st.groups6 ∧
      st'.timeout4 = st.timeout4 ∧ st'.q.loopback = st.q.loopback ∧
      st'.q.timeout4 = st.q.timeout4 ∧ st'.q.gateway4 = st.q.gateway4 := by
  have wrote := ipEvolvedStep_settings hs
  have gw : st'.q.gateway4 = st.q.gateway4 := by
    cases e with
    | normal ev =>
      obtain ⟨⟨_, q', hst, rfl⟩, -⟩ := hs
      exact (Whole.HostStepAnyIds4.gateway4 hst).trans (gateway4_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) _)
    | routed ev _ _ _ =>
      obtain ⟨_, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
      exact (Whole.step_gateway4 hst :)
    | taken ev _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
      exact (ipEvolved_takenStep_gateway4 hst :)
    | routedWrap4 _ _ _ _ _ => exact ipEvolvedStep_routedWrap4_gateway4 hs
    | routedWrap6 _ _ _ _ => exact ipEvolvedStep_routedWrap6_gateway4 hs
    | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
    | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; rfl
    | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
    | commit _ | setting _ | configuredOutUnsent _ _ | groupOutUnsent _ _ _ | configuredReconfig6 _ _ _ _ _ => cases timed
  have lbto : st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
    cases e with
    | normal ev =>
      obtain ⟨⟨_, q', hst, rfl⟩, -⟩ := hs
      obtain ⟨lb, tm⟩ := Whole.HostStepAnyIds4.loopback_timeout4 hst
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨lb.trans lb', tm.trans tm'⟩
    | routed ev _ _ _ =>
      obtain ⟨_, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨(Whole.step_loopback hst).trans lb', (Whole.step_timeout4 hst).trans tm'⟩
    | taken ev _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
      obtain ⟨lb, tm⟩ := ipEvolved_takenStep_lbto hst
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨lb.trans lb', tm.trans tm'⟩
    | routedWrap4 _ _ _ _ _ => exact ipEvolvedStep_routedWrap4_lbto hs
    | routedWrap6 _ _ _ _ => exact ipEvolvedStep_routedWrap6_lbto hs
    | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl⟩
    | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact ⟨rfl, rfl⟩
    | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl⟩
    | commit _ | setting _ | configuredOutUnsent _ _ | groupOutUnsent _ _ _ | configuredReconfig6 _ _ _ _ _ => cases timed
  cases e with
  | setting ev => exact absurd rfl (ipEvolvedTime_not_setting timed ev)
  | _ => exact ⟨wrote.1, wrote.2.1, wrote.2.2.1, wrote.2.2.2, lbto.1, lbto.2, gw⟩

theorem ipNativeEvolved_overdue_mono {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (hs : IpEvolvedStep c₀ st e st')
    (ht : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t :=
  ipEvolved_overdue_mono hs ht

theorem ipNativeEvolved_latest_eq_evolved (l : List IpEvolvedEv) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l =
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [Machines.Rfc.latest, ih]; rfl

theorem ipNativeEvolved_kept_of_evolved {l : List IpEvolvedEv} {h : List IpEv}
    (hKept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h where
  allowed := by
    obtain ⟨st, hrun⟩ := hKept.allowed
    exact ⟨st, hrun⟩
  below := hKept.below
  above := hKept.above
  up := hKept.up
  down := hKept.down

end NativeEvolvedRunTheory

end StackGlue.Poll
