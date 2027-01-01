import IpLayer.Inv.Six
import IpLayer.Top.Runs.Routed

/-! # Where the addresses of a run's state come from

Only a configuration changes the IPv4 addresses of IP's rules, or which IPv6 addresses are configured.
A report of the link says which of the configured ones are unique and which are deprecated. So the
addresses a run ends with are among those it had before, or in a configuration on its log. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

/-- `P4` holds of each IPv4 address of `addrs4`, and `P6` of each IPv6 address configured in `six`. -/
structure AddressesAre (P4 : Cidr4 → Prop) (P6 : List UInt8 × Nat → Prop) (addrs4 : List Cidr4) (six : Whole.Six) :
    Prop where
  fours : ∀ c ∈ addrs4, P4 c
  sixes : ∀ c ∈ six.configured.map (·.cidr), P6 c

/-- A report changes no configured address. -/
theorem sixAfterReport_cidrs (six : Whole.Six) (ev : Whole.Ev) :
    (sixAfterReport six ev).configured.map (·.cidr) = six.configured.map (·.cidr) := by
  have mark (a : List UInt8) (b d : Bool) : (six.mark a b d).configured.map (·.cidr) = six.configured.map (·.cidr) := by
    simp only [Whole.Six.mark, List.map_map]
    exact List.map_congr_left fun e _ => by simp only [Function.comp]; split <;> rfl
  have outdate (a : List UInt8) (b : Bool) :
      (six.deprecate a b).configured.map (·.cidr) = six.configured.map (·.cidr) := by
    simp only [Whole.Six.deprecate, List.map_map]
    exact List.map_congr_left fun e _ => by simp only [Function.comp]; split <;> rfl
  cases ev with
  | linkAddress report => cases report <;> first | exact mark _ _ _ | exact outdate _ _
  | _ => rfl

/-- A report changes no configured gateway. -/
private theorem sixAfterReport_gateway (six : Whole.Six) (ev : Whole.Ev) : (sixAfterReport six ev).gateway = six.gateway := by
  cases ev with
  | linkAddress report => cases report <;> rfl
  | _ => rfl

/-- A configuration leaves the state its own addresses, and every other event those before it, and the gateways. -/
theorem ipNativeRoutedStep_addresses {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') :
    (∃ change, e = .evolved (.commit change) ∧ st'.addrs4 = change.addrs4 ∧ st'.q.six = change.six) ∨
      (st'.addrs4 = st.addrs4 ∧ st'.q.six.configured.map (·.cidr) = st.q.six.configured.map (·.cidr) ∧
        (st'.gateway4, st'.q.six.gateway) = (st.gateway4, st.q.six.gateway)) := by
  have same {a b : IpEvolvedState} (four : b.addrs4 = a.addrs4) (six : b.q.six = a.q.six)
      (gateway4 : b.gateway4 = a.gateway4 := by rfl) : b.addrs4 = a.addrs4 ∧
      b.q.six.configured.map (·.cidr) = a.q.six.configured.map (·.cidr) ∧
        (b.gateway4, b.q.six.gateway) = (a.gateway4, a.q.six.gateway) :=
    ⟨four, by rw [six], by rw [six, gateway4]⟩
  cases e with
  | evolved ev =>
    have hs := step.1
    cases ev with
    | commit change => obtain ⟨_, rfl⟩ := hs; exact .inl ⟨_, rfl, rfl, rfl⟩
    | normal _ => obtain ⟨⟨_, _, _, rfl⟩, six⟩ := hs; exact .inr (same rfl six)
    | routed _ _ _ _ => obtain ⟨_, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs; exact .inr (same rfl (Whole.step_six hst :))
    | taken _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs; exact .inr (same rfl (takenStep_six hst :))
    | routedWrap4 _ _ _ _ _ =>
      have kept := ipEvolvedStep_routedWrap4_frame_fields hs
      exact .inr (same kept.2.1 kept.2.2.2.2.2.2 kept.1)
    | routedWrap6 _ _ _ _ =>
      have kept := ipEvolvedStep_routedWrap6_frame_fields hs
      exact .inr (same kept.2.1 kept.2.2.2.2.2.2 kept.1)
    | setting _ => exact .inr (same (IpSettingStep.kept hs).addrs4 (IpSettingStep.kept hs).six (IpSettingStep.kept hs).gateway4)
    | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact .inr (same rfl rfl)
    | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact .inr (same rfl rfl)
    | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact .inr (same rfl rfl)
    | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; exact .inr (same rfl rfl)
    | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact .inr (same rfl rfl)
    | configuredReconfig6 ev _ _ _ six' =>
      obtain ⟨⟨_, after⟩, _, _, _, moved⟩ := hs
      have cidrs : six'.configured.map (·.cidr) = st.q.six.configured.map (·.cidr) := by
        rw [after]; exact sixAfterReport_cidrs _ _
      have gateway : six'.gateway = st.q.six.gateway := by rw [after]; exact sixAfterReport_gateway _ _
      rcases moved with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact .inr ⟨rfl, cidrs, congrArg (Prod.mk _) gateway⟩
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact .inr (same rfl rfl)
  | inHost => obtain ⟨_, _, move, rfl⟩ := step.inside; exact .inr (same rfl (takenStep_six move.step :))
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact .inr (same rfl rfl)
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .inr (same rfl rfl)

/-- **The addresses after a longer log**: what holds of those after `l`, and of those of every
configuration logged since, holds of those after the whole log. -/
theorem ipNativeRoutedRuns_addressesAre {P4 : Cidr4 → Prop} {P6 : List UInt8 × Nat → Prop}
    {l : List IpNativeRoutedEv} {st : IpEvolvedState} (first : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (before : AddressesAre P4 P6 st.addrs4 st.q.six) {more : List IpNativeRoutedEv}
    (commits : ∀ change, .evolved (.commit change) ∈ more → AddressesAre P4 P6 change.addrs4 change.six)
    {st' : IpEvolvedState} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ more) st') :
    AddressesAre P4 P6 st'.addrs4 st'.q.six := by
  induction more using List.reverseRecOn generalizing st' with
  | nil =>
    rw [List.append_nil] at runs
    have same := ipNativeRoutedRuns_det first runs
    rw [← same.2.1, ← same.2.2.2.2.2.2]
    exact before
  | append_singleton more e ih =>
    rw [← List.append_assoc] at runs
    obtain ⟨mid, prior, step⟩ := ipNativeRoutedRuns_snoc_inv runs
    have held := ih (fun change here => commits change (List.mem_append_left _ here)) prior
    rcases ipNativeRoutedStep_addresses step with ⟨change, rfl, four, six⟩ | ⟨four, six, -⟩
    · rw [four, six]; exact commits change (List.mem_append_right _ (.head _))
    · exact ⟨by rw [four]; exact held.fours, by rw [six]; exact held.sixes⟩

/-- **While no configuration is logged**, the IPv4 addresses, configured IPv6 CIDRs and gateways stay. -/
theorem ipNativeRoutedRuns_unconfigured_settings {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (first : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) {more : List IpNativeRoutedEv} {st' : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ more) st')
    (plain : ∀ change, .evolved (.commit change) ∉ more) :
    st'.addrs4 = st.addrs4 ∧
      st'.q.six.configured.map (·.cidr) = st.q.six.configured.map (·.cidr) ∧
      (st'.gateway4, st'.q.six.gateway) = (st.gateway4, st.q.six.gateway) := by
  induction more using List.reverseRecOn generalizing st' with
  | nil =>
    rw [List.append_nil] at runs
    have same := ipNativeRoutedRuns_det first runs
    exact ⟨same.2.1.symm, by rw [same.2.2.2.2.2.2], by rw [same.1, same.2.2.2.2.2.2]⟩
  | append_singleton more e ih =>
    rw [← List.append_assoc] at runs
    obtain ⟨mid, prior, step⟩ := ipNativeRoutedRuns_snoc_inv runs
    have ⟨addrs4, addrs6, gateways⟩ := ih prior fun change here => plain change (List.mem_append_left _ here)
    rcases ipNativeRoutedStep_addresses step with ⟨change, rfl, -⟩ | ⟨four, six, kept⟩
    · exact absurd (List.mem_append_right _ (.head _)) (plain change)
    · exact ⟨four.trans addrs4, six.trans addrs6, kept.trans gateways⟩

/-- **While no configuration is logged**, the IPv4 addresses and the gateway stay. -/
theorem ipNativeRoutedRuns_unconfigured {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (first : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) {more : List IpNativeRoutedEv} {st' : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ more) st')
    (plain : ∀ change, .evolved (.commit change) ∉ more) :
    st'.addrs4 = st.addrs4 ∧ st'.gateway4 = st.gateway4 := by
  obtain ⟨four, _, gateway⟩ := ipNativeRoutedRuns_unconfigured_settings first runs plain
  exact ⟨four, congrArg Prod.fst gateway⟩

#print axioms ipNativeRoutedStep_addresses
#print axioms ipNativeRoutedRuns_unconfigured
#print axioms ipNativeRoutedRuns_unconfigured_settings
#print axioms ipNativeRoutedRuns_addressesAre

end IpLayerTop
