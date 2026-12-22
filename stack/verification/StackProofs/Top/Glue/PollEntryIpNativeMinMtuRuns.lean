import StackProofs.Top.Glue.PollEntryIpNativeMinMtu

/-! # Pure run theory for `ipNativeEvolvedRfc` (`68..65535`) and strong-to-native run embedding

Proves the complete run-inversion, `SpecInv`, determinism, `Overdue` monotonicity,
`Recoverable ↔ NativeEvolvedOnTimeLog ∧ ¬ Overdue`, `OnTime`, and `Finished` theory
for `ipNativeEvolvedRfc` over the entire native `68..65535` MTU range (draining
retained IPv4 reassemblies via `Expire4NativeSilence` when `68 ≤ c₀.mtu.val < 96`
with zero `v4_expirable_of_zero` / `576` premise), plus unconditional strong-to-native
run embedding from `IpEvolvedRuns` and `Whole.HostStep`. -/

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

theorem ipNativeEvolvedRuns_snoc_inv {l : List IpEvolvedEv} {e : IpEvolvedEv} {st' : IpEvolvedState}
    (h : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [e]) st') :
    ∃ st, IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st ∧ IpNativeEvolvedStep c₀ st e st' := by
  generalize hl : l ++ [e] = L at h
  cases h with
  | nil => simp at hl
  | @snoc log s0 s1 e0 h0 hs =>
    obtain ⟨rfl, he⟩ := List.append_inj' hl (by simp)
    cases he; exact ⟨s0, h0, hs⟩

/-- Unconditional strong-to-native run embedding for any start predicate `ctor`. -/
theorem ipEvolvedRuns_toNative {ctor : Whole.State → Prop} {l : List IpEvolvedEv}
    {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st := by
  induction h with
  | nil hi => exact .nil hi
  | snoc _ hs ih => exact .snoc ih (ipEvolvedStep_imp_native hs)

/-- But for the expiry of an IPv4 reassembly the native rule is the evolved one. -/
theorem native_step_to_evolved_of_non_expire4 {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (h : ∀ now k owe, e ≠ .configuredExpire4 now k owe)
    (hs : IpNativeEvolvedStep c₀ st e st') :
    IpEvolvedStep c₀ st e st' := by
  cases e with
  | configuredExpire4 now k owe => exact absurd rfl (h now k owe)
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ => exact hs

theorem ipNativeEvolvedStep_specInv {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeEvolvedStep c₀ st e st') :
    IpLayerRuns.SpecInv st'.q := by
  cases e with
  | configuredExpire4 _ k _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolvedStep_specInv hinv (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs)

theorem ipNativeEvolvedRuns_specInv {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.1
  | snoc _ hs ih => exact ipNativeEvolvedStep_specInv ih hs

/-- What each event writes to the settings. -/
theorem ipNativeEvolvedStep_settings {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpNativeEvolvedStep c₀ st e st') :
    st'.anyIp = e.anyIpAfter st.anyIp ∧ st'.groups4 = e.groups4After st.groups4 ∧
      st'.groups6 = e.groups6After st.groups6 ∧
      st'.timeout4 = e.timeout4After st.timeout4 := by
  cases e with
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolvedStep_settings (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs)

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

/-- An event with a time of its own leaves every setting as it was, the RFC state's loopback
setting, IPv4 reassembly timeout and IPv4 default gateway included. -/
theorem ipNativeEvolvedStep_keeps_settings {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (timed : ipEvolvedTime c₀ e = some t) (hs : IpNativeEvolvedStep c₀ st e st') :
    st'.anyIp = st.anyIp ∧ st'.groups4 = st.groups4 ∧ st'.groups6 = st.groups6 ∧
      st'.timeout4 = st.timeout4 ∧ st'.q.loopback = st.q.loopback ∧
      st'.q.timeout4 = st.q.timeout4 ∧ st'.q.gateway4 = st.q.gateway4 := by
  have wrote := ipNativeEvolvedStep_settings hs
  have gw : st'.q.gateway4 = st.q.gateway4 := by
    cases e with
    | normal ev =>
      obtain ⟨⟨_, q', hst, rfl⟩, -⟩ := hs
      exact hst.gateway4.trans (gateway4_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) _)
    | routed ev _ _ _ =>
      obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs
      exact Whole.step_gateway4 hst
    | taken ev _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, q', hst, rfl⟩ := hs
      exact ipEvolved_takenStep_gateway4 hst
    | routedWrap4 _ _ _ _ _ _ => exact ipEvolvedStep_routedWrap4_gateway4 hs
    | routedWrap6 _ _ _ _ => exact ipEvolvedStep_routedWrap6_gateway4 hs
    | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; rfl
    | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
    | commit _ | setting _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ => cases timed
  have lbto : st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
    cases e with
    | normal ev =>
      obtain ⟨⟨_, q', hst, rfl⟩, -⟩ := hs
      obtain ⟨lb, tm⟩ := Whole.HostStep.loopback_timeout4 hst
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨lb.trans lb', tm.trans tm'⟩
    | routed ev _ _ _ =>
      obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨(Whole.step_loopback hst).trans lb', (Whole.step_timeout4 hst).trans tm'⟩
    | taken ev _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, q', hst, rfl⟩ := hs
      obtain ⟨lb, tm⟩ := ipEvolved_takenStep_lbto hst
      obtain ⟨lb', tm'⟩ := lbto_after_of_not_setsHost (not_setsHost_of_timed (ev := ev) timed) st.q.loopback
        st.q.timeout4
      exact ⟨lb.trans lb', tm.trans tm'⟩
    | routedWrap4 _ _ _ _ _ _ => exact ipEvolvedStep_routedWrap4_lbto hs
    | routedWrap6 _ _ _ _ => exact ipEvolvedStep_routedWrap6_lbto hs
    | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl⟩
    | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl⟩
    | commit _ | setting _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ => cases timed
  cases e with
  | setting ev => exact absurd rfl (ipEvolvedTime_not_setting timed ev)
  | _ => exact ⟨wrote.1, wrote.2.1, wrote.2.2.1, wrote.2.2.2, lbto.1, lbto.2, gw⟩

/-- The settings of a run's state are those its events wrote, one after another, from the
start's. -/
theorem ipNativeEvolvedRuns_settings {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) :
    st.anyIp = l.foldl IpEvolvedEv.anyIpAfter c₀.any_ip ∧
      st.groups4 = l.foldl IpEvolvedEv.groups4After g4 ∧
      st.groups6 = l.foldl IpEvolvedEv.groups6After g6 ∧
      st.timeout4 = l.foldl IpEvolvedEv.timeout4After c₀.reassembly_timeout_ms := by
  induction h with
  | nil hi =>
    obtain ⟨_, a, b, c, d, _⟩ := hi.1
    exact ⟨a, b, c, d⟩
  | snoc _ hs ih =>
    obtain ⟨a, b, c, d⟩ := ipNativeEvolvedStep_settings hs
    obtain ⟨a', b', c', d'⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [a, a'], by rw [b, b'], by rw [c, c'], by rw [d, d']⟩

/-- A step from states with the same settings, host and reassembly ends in such states. -/
theorem ipNativeEvolvedStep_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpEvolvedEv}
    (hpw : s1.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hlb : s1.q.loopback = s2.q.loopback) (hto4 : s1.q.timeout4 = s2.q.timeout4)
    (hqg : s1.q.gateway4 = s2.q.gateway4)
    (hg4 : s1.groups4 = s2.groups4) (hg6 : s1.groups6 = s2.groups6)
    (hgw : s1.gateway4 = s2.gateway4) (he4 : s1.addrs4 = s2.addrs4)
    (hr4 : s1.routes4 = s2.routes4) (hr6 : s1.routes6 = s2.routes6)
    (hre : s1.q.reasm = s2.q.reasm) (hhe : s1.q.held = s2.q.held) (hsi : s1.q.six = s2.q.six)
    (h1 : IpNativeEvolvedStep c₀ s1 e s1') (h2 : IpNativeEvolvedStep c₀ s2 e s2') :
    s1'.gateway4 = s2'.gateway4 ∧ s1'.addrs4 = s2'.addrs4 ∧
    s1'.routes4 = s2'.routes4 ∧ s1'.routes6 = s2'.routes6 ∧
    s1'.q.reasm = s2'.q.reasm ∧ s1'.q.held = s2'.q.held ∧ s1'.q.six = s2'.q.six ∧
    s1'.q.loopback = s2'.q.loopback ∧ s1'.q.timeout4 = s2'.q.timeout4 ∧
    s1'.q.gateway4 = s2'.q.gateway4 := by
  cases e with
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi, hlb, hto4, hqg⟩
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolvedStep_det hpw hlb hto4 hqg hg4 hg6 hgw he4 hr4 hr6 hre hhe hsi
      (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) h1)
      (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) h2)

theorem ipNativeEvolvedRuns_det {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six ∧
    s1.q.loopback = s2.q.loopback ∧ s1.q.timeout4 = s2.q.timeout4 ∧
    s1.q.gateway4 = s2.q.gateway4 := by
  induction h1 generalizing s2 with
  | nil hi1 =>
    have hi2 := ipNativeEvolvedRuns_nil_inv h2
    exact ⟨hi1.1.1.trans hi2.1.1.symm, hi1.2.1.trans hi2.2.1.symm,
      hi1.2.2.1.trans hi2.2.2.1.symm, hi1.2.2.2.1.trans hi2.2.2.2.1.symm,
      hi1.2.2.2.2.1.fields.reasm_nil.trans hi2.2.2.2.2.1.fields.reasm_nil.symm,
      hi1.2.2.2.2.1.fields.held_none.trans hi2.2.2.2.2.1.fields.held_none.symm,
      hi1.2.2.2.2.2.1.1.trans hi2.2.2.2.2.2.1.1.symm,
      hi1.2.2.2.2.2.1.2.2.1.trans hi2.2.2.2.2.2.1.2.2.1.symm,
      hi1.2.2.2.2.2.1.2.2.2.trans hi2.2.2.2.2.2.1.2.2.2.symm,
      hi1.2.2.2.2.2.1.2.1.trans hi2.2.2.2.2.2.1.2.1.symm⟩
  | snoc hprev1 hs1 ih =>
    obtain ⟨s0, hprev2, hs2⟩ := ipNativeEvolvedRuns_snoc_inv h2
    obtain ⟨a, b, c, d, e, f, g, lb, tm, qg⟩ := ih hprev2
    obtain ⟨_, p4, p6, _⟩ := ipNativeEvolvedRuns_settings hprev1
    obtain ⟨_, r4, r6, _⟩ := ipNativeEvolvedRuns_settings hprev2
    exact ipNativeEvolvedStep_det (ipNativeEvolvedRuns_specInv hprev1).1 lb tm qg
      (p4.trans r4.symm) (p6.trans r6.symm) a b c d e f g hs1 hs2

theorem ipNativeEvolved_overdue_runs {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState} {t : Nat}
    (h1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.q.Overdue t → s2.q.Overdue t :=
  ipEvolved_overdue_congr (ipNativeEvolvedRuns_det h1 h2).2.2.2.2.1

theorem ipNativeEvolved_overdue_mono {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (hs : IpNativeEvolvedStep c₀ st e st')
    (ht : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t := by
  intro hov
  cases e with
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨k, r, hm, hu, hl⟩ := hov
    exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolved_overdue_mono (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs) ht hov

private theorem native_list_snoc_split {α : Type} {l pre : List α} {e ev x : α} {xs : List α}
    (h : l ++ [e] = pre ++ ev :: x :: xs) :
    ∃ mid, l = pre ++ ev :: mid ∧ mid ++ [e] = x :: xs := by
  induction pre generalizing l with
  | nil =>
    cases l with
    | nil => simp at h
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact ⟨ys, by rw [h.1]; rfl, h.2⟩
  | cons a ps ih =>
    cases l with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨mid, hm1, hm2⟩ := ih h.2
      exact ⟨mid, by rw [h.1, hm1]; rfl, hm2⟩

theorem ipNativeEvolved_onTimeLog_snoc {l : List IpEvolvedEv} {e : IpEvolvedEv} {st : IpEvolvedState}
    (hlog : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (he : ∀ t, ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t) :
    NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [e]) := by
  intro pre ev post st0 t hEq hpre ht
  cases post with
  | nil =>
    have hEq' : l ++ [e] = pre ++ [ev] := hEq
    obtain ⟨hl, hev⟩ := List.append_inj' hEq' (by simp)
    have hev' : e = ev := by simpa using hev
    subst hl; subst hev'
    exact fun hov => he t ht (ipNativeEvolved_overdue_runs hpre hrun hov)
  | cons x xs =>
    obtain ⟨mid, hmid, _⟩ := native_list_snoc_split hEq
    exact hlog pre ev mid st0 t hmid hpre ht

theorem ipNativeEvolved_onTimeLog_prefix {l ext : List IpEvolvedEv}
    (h : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext)) :
    NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l := fun pre e post st t hEq hpre ht =>
  h pre e (post ++ ext) st t (by rw [hEq]; simp [List.append_assoc]) hpre ht

theorem ipNativeEvolved_step_keeps_entry {st st' : IpEvolvedState} {e : IpEvolvedEv}
    {k : Key} {r : Reassembly} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeEvolvedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, ipEvolvedTime c₀ e = some te → t ≤ te)
    (hnot : ∀ te, ipEvolvedTime c₀ e = some te → ¬ st.q.Overdue te) :
    (k, r) ∈ st'.q.reasm := by
  cases e with
  | configuredExpire4 now _ _ =>
    exfalso; have hle := hfrom now rfl
    exact hnot now rfl ⟨k, r, hmem, hun, by omega⟩
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolved_step_keeps_entry hinv
      (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs) hmem hun hsound hlate hfrom hnot

theorem ipNativeEvolved_not_overdue_of_recoverable {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hsound : ∀ k r, (k, r) ∈ st.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (t : Nat) (hrec : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t) :
    NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l ∧ ¬ st.q.Overdue t := by
  obtain ⟨ext, _, hfrom, ⟨⟨stf, hrunf, _, hreasmf, _⟩, hlogf⟩⟩ := hrec
  refine ⟨ipNativeEvolved_onTimeLog_prefix hlogf, fun ⟨k, r, hm, hu, hlate⟩ => ?_⟩
  have hkeep : ∀ ex : List IpEvolvedEv, (∃ rest, ext = ex ++ rest) →
      ∀ st', IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ex) st' → (k, r) ∈ st'.q.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ st' h'; rw [List.append_nil] at h'
      rw [← (ipNativeEvolvedRuns_det hrun h').2.2.2.2.1]; exact hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ st' h'; rw [← List.append_assoc] at h'
      obtain ⟨st0, h0, hs0⟩ := ipNativeEvolvedRuns_snoc_inv h'
      have hk0 := ih ⟨e :: rest, by rw [hext]; simp⟩ st0 h0
      exact ipNativeEvolved_step_keeps_entry (ipNativeEvolvedRuns_specInv h0) hs0 hk0 hu
        (hsound k r hm hu) hlate (fun te hte => hfrom e (by rw [hext]; simp) te hte)
        (fun te hte => hlogf (l ++ ex0) e rest st0 te (by rw [hext]; simp [List.append_assoc]) h0 hte)
  have := hkeep ext ⟨[], by simp⟩ stf hrunf
  rw [hreasmf] at this; cases this

private theorem native_min_deadline_entry :
    ∀ (l : List (Key × Reassembly)), l ≠ [] →
      ∃ e ∈ l, ∀ x ∈ l, e.2.deadline ≤ x.2.deadline
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := native_min_deadline_entry (b :: rest) (by simp)
    by_cases hle : a.2.deadline ≤ m.2.deadline
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

private theorem drain_native_evolved_reasm :
    ∀ (n : Nat) (l : List IpEvolvedEv) (st : IpEvolvedState) (t : Nat),
      st.q.reasm.length = n →
      IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st →
      NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      st.q.held = none →
      (∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      (∀ e ∈ st.q.reasm, t ≤ e.2.deadline) →
      ∃ ext st' T, t ≤ T ∧
        IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
        st'.q.reasm = [] ∧ st'.q.held = none ∧
        (∀ f ∈ st'.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l st t hlen hrun hlog hheld howed hdl
    by_cases hnil : st.q.reasm = []
    · exact ⟨[], st, t, le_refl _, by simpa using hrun, by simpa using hlog,
        (fun _ h => by cases h), (fun _ h => by cases h), hnil, hheld, howed⟩
    · obtain ⟨⟨k, r⟩, hmem, hmin⟩ := native_min_deadline_entry st.q.reasm hnil
      set d := r.deadline
      have htd : t ≤ d := hdl (k, r) hmem
      have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
        have := (ipNativeEvolvedRuns_specInv hrun).2 e.1 e.2 m z he hf
        rw [hheld] at this; simp at this
      have hno : ¬ st.q.Overdue d := fun ⟨k1, r1, hm1, _, hl1⟩ => by
        have hle1 : d ≤ r1.deadline := hmin (k1, r1) hm1
        omega
      have hstepEx : ∃ ev st1,
          IpNativeEvolvedStep c₀ st ev st1 ∧
          (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
          ipEvolvedTime c₀ ev = some d ∧
          st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)) ∧
          st1.q.held = none ∧
          (∀ f ∈ st1.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) := by
        cases hk : k with
        | v6 s dst id =>
          have hStep6 : Whole.Step (st.hostConfig c₀) ipChoices st.q
              (.expireReasm6 d k none)
              { st.q with reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)),
                          held := if st.q.held = some k then none else st.q.held } :=
            ⟨r, hmem, ⟨s, dst, id, hk⟩, le_refl _,
              hunf (k, r) hmem, trivial, by simp [Whole.State.owe]⟩
          exact ⟨.normal (.expireReasm6 d k none), _,
            (IpEvolvedStep.normal (by exact fun no => no) _ (by intro h; cases h) hStep6),
            ⟨rfl, rfl⟩, rfl, by simp [hk], by simp [hheld], howed⟩
        | v4 s dst pr id =>
          set cfg := st.hostConfig c₀
          by_cases hRep : ∃ z fs, r.zero = some z ∧ r.abandoned = false ∧
              st.q.owed.length < st.q.ring ∧ cfg.local4 (destination4 z.header) = true ∧
              Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths d z fs
          · obtain ⟨z, fs, hz, hab, hring, hloc, hok⟩ := hRep
            refine ⟨.configuredExpire4 d k fs, _,
              ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem,
                Or.inr ⟨z, hz, hab, hring, hloc, hok⟩, rfl⟩,
              ⟨rfl, rfl⟩, rfl, by simp [hk], by simp [hheld], fun f hf => ?_⟩
            rcases List.mem_append.mp hf with h1 | h2
            · exact howed f h1
            · obtain ⟨_, _, _, _, _, _, hfw⟩ := hok; exact ⟨(hfw f h2).1, (hfw f h2).2.1⟩
          · have hSil : r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
                ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
                  Expire4NativeSilence c₀ z ∨
                  ¬ ∃ fs, Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths d z fs) := by
              cases hz : r.zero with
              | none => exact Or.inl rfl
              | some z =>
                cases hab : r.abandoned with
                | true => exact Or.inr (Or.inl rfl)
                | false =>
                  by_cases hring : st.q.ring ≤ st.q.owed.length
                  · exact Or.inr (Or.inr (Or.inl hring))
                  · cases hloc : cfg.local4 (destination4 z.header) with
                    | false => exact Or.inr (Or.inr (Or.inr ⟨z, rfl, Or.inl hloc⟩))
                    | true =>
                      exact Or.inr (Or.inr (Or.inr ⟨z, rfl, Or.inr (Or.inr fun ⟨fs, hfs⟩ =>
                        hRep ⟨z, fs, hz, hab, by omega, hloc, hfs⟩)⟩))
            exact ⟨.configuredExpire4 d k [], _,
              ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem,
                Or.inl ⟨rfl, hSil⟩, rfl⟩,
              ⟨rfl, rfl⟩, rfl, by simp [hk], by simp [hheld], by simpa using howed⟩
      obtain ⟨ev, st1, hst1, hown1, htm1, hre1, hhe1, how1⟩ := hstepEx
      have hrun1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
      have hlog1 : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
        ipNativeEvolved_onTimeLog_snoc hlog hrun (fun te hte => by
          rw [htm1, Option.some.injEq] at hte; subst hte; exact hno)
      have hlt : st1.q.reasm.length < n := by
        rw [← hlen, hre1]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨(k, r), hmem, by simp⟩
      obtain ⟨ext2, st', T, hdT, hrun2, hlog2, hown2, hfrom2, hre2, hhe2, how2⟩ :=
        ih st1.q.reasm.length hlt (l ++ [ev]) st1 d rfl hrun1 hlog1 hhe1 how1
          (fun e he => by rw [hre1] at he; exact hmin e (List.mem_filter.mp he).1)
      refine ⟨ev :: ext2, st', T, le_trans htd hdT,
        by simpa [List.append_assoc] using hrun2,
        by simpa [List.append_assoc] using hlog2, ?_, ?_, hre2, hhe2, how2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hown1
        · exact hown2 x hx'
      · intro x hx tx htx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [show (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time x = some d from htm1,
            Option.some.injEq] at htx; omega
        · exact le_trans htd (hfrom2 x hx' tx htx)

private theorem drain_native_evolved_owed :
    ∀ (fs : List StackBoundary.Frame) (l : List IpEvolvedEv) (st : IpEvolvedState) (T : Nat),
      st.q.owed = fs → st.q.reasm = [] → st.q.held = none →
      (∀ f ∈ fs, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st →
      NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      ∃ ext st',
        IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).From T ext ∧
        st'.q.owed = [] ∧ st'.q.reasm = [] ∧ st'.q.held = none := by
  intro fs
  induction fs with
  | nil =>
    intro l st T hnil hre hhe _ hrun hlog
    exact ⟨[], st, by simpa using hrun, by simpa using hlog,
      (fun _ h => by cases h), (fun _ h => by cases h), hnil, hre, hhe⟩
  | cons f rest ih =>
    intro l st T hcons hre hhe hwire hrun hlog
    set cfg := st.hostConfig c₀
    set is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
    have hfW := hwire f List.mem_cons_self
    have hstepEx : ∃ ev st1,
        IpNativeEvolvedStep c₀ st ev st1 ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
        ipEvolvedTime c₀ ev = some T ∧
        st1.q.owed = rest ∧ st1.q.reasm = [] ∧ st1.q.held = none := by
      by_cases hBig : is6 = true ∧
          min (st.q.cfg6 cfg).mtu6 (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) <
            f.bytes.length
      · exact ⟨.normal (.outTooBig T f), { st with q := { st.q with owed := rest } },
          (IpEvolvedStep.normal id _ (by intro h; cases h) ⟨rest, hcons, hBig.1, hBig.2, rfl⟩),
          ⟨rfl, rfl⟩, rfl, rfl, hre, hhe⟩
      · refine ⟨.configuredOut T f, _,
          ⟨rest, hcons, hfW.1, hfW.2, fun h6 => ?_, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, hre, hhe⟩
        have hle : f.bytes.length ≤ min (st.q.cfg6 cfg).mtu6
            (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) := by
          by_contra hlt; exact hBig ⟨h6, by omega⟩
        exact ⟨le_trans hle (Nat.min_le_left _ _), le_trans hle (Nat.min_le_right _ _)⟩
    obtain ⟨ev, st1, hst1, hown1, htm1, ho1, hr1, hh1⟩ := hstepEx
    have hrun1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
    have hlog1 : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
      ipNativeEvolved_onTimeLog_snoc hlog hrun (fun _ _ ⟨_, _, hm, _⟩ => by rw [hre] at hm; cases hm)
    obtain ⟨ext2, st', hrun2, hlog2, hown2, hfrom2, ho2, hr2, hh2⟩ :=
      ih (l ++ [ev]) st1 T ho1 hr1 hh1 (fun x hx => hwire x (List.mem_cons_of_mem _ hx)) hrun1 hlog1
    refine ⟨ev :: ext2, st', by simpa [List.append_assoc] using hrun2,
      by simpa [List.append_assoc] using hlog2, ?_, ?_, ho2, hr2, hh2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hown1
      · exact hown2 x hx'
    · intro x hx tx htx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [show (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time x = some T from htm1,
          Option.some.injEq] at htx; omega
      · exact hfrom2 x hx' tx htx

/-- Any native-MTU evolved state with no held slot, wire-bounded owed frames, an
on-time log, and no overdue reassembly at `t` is recoverable from `t` across the
entire `68..65535` MTU range. -/
theorem ipNativeEvolved_recoverable_of_not_overdue {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hlog : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) (t : Nat)
    (hno : ¬ st.q.Overdue t) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
    have := (ipNativeEvolvedRuns_specInv hrun).2 e.1 e.2 m z he hf
    rw [hheld] at this; simp at this
  have hdl : ∀ e ∈ st.q.reasm, t ≤ e.2.deadline := fun e he => by
    by_contra hlt
    exact hno ⟨e.1, e.2, he, hunf e he, by omega⟩
  obtain ⟨ext1, st1, T, htT, hrun1, hlog1, hown1, hfrom1, hre1, hhe1, how1⟩ :=
    drain_native_evolved_reasm st.q.reasm.length l st t rfl hrun hlog hheld howed hdl
  obtain ⟨ext2, st2, hrun2, hlog2, hown2, hfrom2, ho2, hr2, hh2⟩ :=
    drain_native_evolved_owed st1.q.owed (l ++ ext1) st1 T rfl hre1 hhe1 how1 hrun1 hlog1
  refine ⟨ext1 ++ ext2, ?_, ?_, ⟨⟨st2, by simpa [List.append_assoc] using hrun2, ho2, hr2, hh2⟩,
    by simpa [List.append_assoc] using hlog2⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hown1 x h1
    · exact hown2 x h2
  · intro x hx tx htx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hfrom1 x h1 tx htx
    · exact le_trans htT (hfrom2 x h2 tx htx)

theorem ipNativeEvolved_onTime_of_runs {l es : List IpEvolvedEv} {st0 st : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (hat : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro hrec
  obtain ⟨hlog0, hno0⟩ := ipNativeEvolved_not_overdue_of_recoverable hrun0 hsound0 t hrec
  have hExt : ∀ (es' : List IpEvolvedEv) (st' : IpEvolvedState),
      IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es') st' →
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' →
      NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ es') ∧
        ¬ st'.q.Overdue t := by
    intro es'
    induction es' using List.reverseRecOn with
    | nil =>
      intro st' h' _
      rw [List.append_nil] at h' ⊢
      exact ⟨hlog0, fun hov => hno0 (ipNativeEvolved_overdue_runs h' hrun0 hov)⟩
    | append_singleton es1 e ih =>
      intro st' h' hat'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeEvolvedRuns_snoc_inv h'
      obtain ⟨hlog1, hno1⟩ := ih st1 h1 (fun x hx => hat' x (List.mem_append_left _ hx))
      have heAt : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t := by
        cases hte : ipEvolvedTime c₀ e with
        | none => exact Or.inl rfl
        | some te =>
          exact Or.inr (congrArg some (hat' e (List.mem_append_right _ (by simp)) te hte))
      refine ⟨by rw [← List.append_assoc]; exact ipNativeEvolved_onTimeLog_snoc hlog1 h1 (fun te hte => by
        rcases heAt with hn | hs
        · rw [hn] at hte; cases hte
        · rw [hs, Option.some.injEq] at hte; subst hte; exact hno1),
        fun hov => hno1 (ipNativeEvolved_overdue_mono hs1 heAt hov)⟩
  obtain ⟨hlog, hno⟩ := hExt es st hrun hat
  exact ipNativeEvolved_recoverable_of_not_overdue hrun hlog hheld howed t hno

theorem ipNativeEvolved_finished_of_nil {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hlog : NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (howed : st.q.owed = []) (hreasm : st.q.reasm = []) (hheld : st.q.held = none) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Finished l :=
  ⟨⟨st, hrun, howed, hreasm, hheld⟩, hlog⟩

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
    exact ⟨st, ipEvolvedRuns_toNative hrun⟩
  below := hKept.below
  above := hKept.above
  up := hKept.up
  down := hKept.down

end NativeEvolvedRunTheory

#print axioms ipEvolvedRuns_toNative
#print axioms ipNativeEvolvedRuns_specInv
#print axioms ipNativeEvolvedRuns_det
#print axioms ipNativeEvolved_overdue_mono
#print axioms ipNativeEvolved_step_keeps_entry
#print axioms ipNativeEvolved_not_overdue_of_recoverable
#print axioms ipNativeEvolved_recoverable_of_not_overdue
#print axioms ipNativeEvolved_onTime_of_runs
#print axioms ipNativeEvolved_finished_of_nil
#print axioms ipNativeEvolved_latest_eq_evolved
#print axioms ipNativeEvolved_kept_of_evolved

end StackGlue.Poll
