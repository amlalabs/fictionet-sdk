import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeRoutedEndOwes4
import StackProofs.Top.Glue.PollEntryIpOpenedRuns

/-! Pure run theory for `ipNativeRoutedRfc`:
`SpecInv`, determinism, `Overdue` monotonicity, `Recoverable` draining via
`.orderedExpire4` / `.evolved (.normal (.expireReasm6 ...))` /
`.evolved (.configuredOutUnsent ...)`, `ipNativeRouted_onTime_of_runs`, and
unconditional `IpNativeEvolvedRuns` → `IpNativeRoutedRuns` embedding. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}

theorem ipNativeRoutedRuns_nil_inv {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ [] st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st := by
  generalize hl : ([] : List IpNativeRoutedEv) = l at h
  cases h with
  | nil hi => exact hi
  | snoc => simp at hl

theorem ipNativeRoutedRuns_snoc_inv {l : List IpNativeRoutedEv} {e : IpNativeRoutedEv} {st' : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [e]) st') :
    ∃ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st ∧ IpNativeRoutedStep c₀ st e st' := by
  generalize hl : l ++ [e] = L at h
  cases h with
  | nil => simp at hl
  | @snoc log s0 s1 e0 h0 hs =>
    obtain ⟨rfl, he⟩ := List.append_inj' hl (by simp)
    cases he; exact ⟨s0, h0, hs⟩

/-- A run of the older relation in which no event is about an IPv4 reassembly's timeout is one
of the routed relation. -/
theorem ipNativeEvolvedRuns_toRouted {ctor : Whole.State → Prop} {l : List IpEvolvedEv}
    {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (other : ∀ e ∈ l, e.byTimeout4 = false) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l.map IpNativeRoutedEv.evolved) st := by
  induction h with
  | nil hi => exact .nil hi
  | snoc _ hs ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc (ih fun e inside => other e (List.mem_append_left _ inside))
      ⟨hs, other _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem ipNativeRoutedStep_specInv {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st') :
    IpLayerRuns.SpecInv st'.q := by
  cases e with
  | evolved ev => exact ipNativeEvolvedStep_specInv hinv hs.1
  | orderedExpire4 _ k _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact hinv
    | some k0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact IpLayerRuns.specInv_remove hinv k0 rfl rfl
  | timed ev =>
    cases ev with
    | set ms => cases hs; exact hinv
    | closed k0 => obtain ⟨_, rfl⟩ := hs; exact hinv
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact takenStep_specInv hinv hst

theorem ipNativeRoutedRuns_specInv {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.1
  | snoc _ hs ih => exact ipNativeRoutedStep_specInv ih hs

/-- `any_ip` after an event. -/
def IpNativeRoutedEv.anyIpAfter (old : Bool) : IpNativeRoutedEv → Bool
  | .evolved ev => ev.anyIpAfter old
  | _ => old

/-- The IPv4 groups joined after an event. -/
def IpNativeRoutedEv.groups4After (old : List U32) : IpNativeRoutedEv → List U32
  | .evolved ev => ev.groups4After old
  | _ => old

/-- The IPv6 groups joined after an event. -/
def IpNativeRoutedEv.groups6After (old : List U128) : IpNativeRoutedEv → List U128
  | .evolved ev => ev.groups6After old
  | _ => old

/-- The reassembly timeout set after an event. -/
def IpNativeRoutedEv.timeout4After (old : U64) : IpNativeRoutedEv → U64
  | .timed (.set ms) => ms
  | _ => old

/-- The smallest timeout set so far, after an event. -/
def IpNativeRoutedEv.leastTimeout4After (old : U64) : IpNativeRoutedEv → U64
  | .timed (.set ms) => leastTimeoutAfter old ms
  | _ => old

/-- The greatest timeout set so far, after an event. -/
def IpNativeRoutedEv.greatestTimeout4After (old : U64) : IpNativeRoutedEv → U64
  | .timed (.set ms) => greatestTimeoutAfter old ms
  | _ => old

/-- What each event writes to the settings. -/
theorem ipNativeRoutedStep_settings {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hs : IpNativeRoutedStep c₀ st e st') :
    st'.anyIp = e.anyIpAfter st.anyIp ∧ st'.groups4 = e.groups4After st.groups4 ∧
      st'.groups6 = e.groups6After st.groups6 ∧
      st'.timeout4 = e.timeout4After st.timeout4 ∧
      st'.leastTimeout4 = e.leastTimeout4After st.leastTimeout4 ∧
      st'.greatestTimeout4 = e.greatestTimeout4After st.greatestTimeout4 := by
  cases e with
  | evolved ev =>
    obtain ⟨a, b, c, d, _, e⟩ := ipNativeEvolvedStep_settings hs.1
    exact ⟨a, b, c, d, e, ipNativeEvolvedStep_greatest hs.1⟩
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | timed ev =>
    cases ev with
    | set ms => cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | closed k0 => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An event with a time of its own leaves every setting as it was. -/
theorem ipNativeRoutedStep_keeps_settings {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (timed : ipNativeRoutedTime c₀ e = some t) (hs : IpNativeRoutedStep c₀ st e st') :
    st'.SameSettings st := by
  cases e with
  | evolved ev =>
    obtain ⟨a, b, c, d, e, f⟩ := ipNativeEvolvedStep_keeps_settings timed hs.1
    exact ⟨a, b, c, d, e, f, ipNativeEvolvedStep_greatest hs.1⟩
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | timed ev =>
    cases ev with
    | set _ => cases timed
    | closed _ => cases timed
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The settings of a run's state are those its events wrote, one after another, from the
start's. -/
theorem ipNativeRoutedRuns_settings {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) :
    st.anyIp = l.foldl IpNativeRoutedEv.anyIpAfter c₀.any_ip ∧
      st.groups4 = l.foldl IpNativeRoutedEv.groups4After g4 ∧
      st.groups6 = l.foldl IpNativeRoutedEv.groups6After g6 ∧
      st.timeout4 = l.foldl IpNativeRoutedEv.timeout4After c₀.reassembly_timeout_ms ∧
      st.leastTimeout4 = l.foldl IpNativeRoutedEv.leastTimeout4After c₀.reassembly_timeout_ms ∧
      st.greatestTimeout4 = l.foldl IpNativeRoutedEv.greatestTimeout4After c₀.reassembly_timeout_ms := by
  induction h with
  | nil hi => exact ⟨hi.1.2.1, hi.1.2.2.1, hi.1.2.2.2.1, hi.1.2.2.2.2.1,
      hi.1.2.2.2.2.2.2.1, hi.1.2.2.2.2.2.2.2⟩
  | snoc _ hs ih =>
    obtain ⟨a, b, c, d, e, f⟩ := ipNativeRoutedStep_settings hs
    obtain ⟨a', b', c', d', e', f'⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [a, a'], by rw [b, b'], by rw [c, c'], by rw [d, d'], by rw [e, e'], by rw [f, f']⟩

/-- An open reassembly keeps its own lifetime through every event that leaves it open. -/
theorem ipNativeRoutedStep_lifetime {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {k : Key}
    {r : Reassembly} (hs : IpNativeRoutedStep c₀ st e st') (hm : (k, r) ∈ st.q.reasm) :
    st'.lifetime k r.first = st.lifetime k r.first := by
  cases e with
  | evolved ev => exact ipNativeEvolvedStep_lifetime hs.1 k r.first
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
    | some _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
  | timed ev =>
    cases ev with
    | set ms => cases hs; exact st.setTimeout_lifetime _ hm
    | closed k0 => obtain ⟨closed, rfl⟩ := hs; exact st.forgetTimeout_lifetime closed hm
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; rfl

private theorem ipNativeRoutedStep_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hpw : s1.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hto : s1.timeout4 = s2.timeout4) (hle : s1.leastTimeout4 = s2.leastTimeout4)
    (hke : s1.kept4 = s2.kept4) (hg4 : s1.groups4 = s2.groups4) (hg6 : s1.groups6 = s2.groups6)
    (hgw : s1.gateway4 = s2.gateway4) (he4 : s1.addrs4 = s2.addrs4)
    (hr4 : s1.routes4 = s2.routes4) (hr6 : s1.routes6 = s2.routes6)
    (hre : s1.q.reasm = s2.q.reasm) (hhe : s1.q.held = s2.q.held) (hsi : s1.q.six = s2.q.six)
    (h1 : IpNativeRoutedStep c₀ s1 e s1') (h2 : IpNativeRoutedStep c₀ s2 e s2') :
    s1'.gateway4 = s2'.gateway4 ∧ s1'.addrs4 = s2'.addrs4 ∧
    s1'.routes4 = s2'.routes4 ∧ s1'.routes6 = s2'.routes6 ∧
    s1'.q.reasm = s2'.q.reasm ∧ s1'.q.held = s2'.q.held ∧ s1'.q.six = s2'.q.six := by
  cases e with
  | evolved ev => exact ipNativeEvolvedStep_det hpw hle hg4 hg6 hgw he4 hr4 hr6 hre hhe hsi h1.1 h2.1
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi⟩
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
      exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi⟩
    | some k0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
      exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi⟩
  | timed ev =>
    cases ev with
    | set _ => cases h1; cases h2; exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi⟩
    | closed _ => obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi⟩
    | own ev _ _ _ _ =>
      have hCfg : s1.hostConfig c₀ = s2.hostConfig c₀ := by
        simp [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
          hle, hg4, hg6, hgw, he4, hsi]
      obtain ⟨_, _, _, _, _, q1', hs1, rfl⟩ := h1; obtain ⟨_, _, _, _, _, q2', hs2, rfl⟩ := h2
      obtain ⟨a, b⟩ := takenStep_det (by rw [IpEvolvedState.hostConfigFor_congr hCfg hre hto hke]) hpw hre hhe hs1 hs2
      exact ⟨hgw, he4, hr4, hr6, a, b, by rw [takenStep_six hs1, takenStep_six hs2, hsi]⟩

private theorem ipNativeRoutedStep_kept_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hto : s1.timeout4 = s2.timeout4) (hke : s1.kept4 = s2.kept4)
    (hre : s1.q.reasm = s2.q.reasm)
    (h1 : IpNativeRoutedStep c₀ s1 e s1') (h2 : IpNativeRoutedStep c₀ s2 e s2') : s1'.kept4 = s2'.kept4 := by
  cases e with
  | evolved ev =>
    rw [(ipNativeEvolvedStep_settings h1.1).2.2.2.2.1, (ipNativeEvolvedStep_settings h2.1).2.2.2.2.1, hke]
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2; exact hke
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h2; exact hke
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2; exact hke
  | timed ev =>
    cases ev with
    | set _ =>
      cases h1; cases h2
      show s1.opened4 = s2.opened4
      unfold IpEvolvedState.opened4 IpEvolvedState.timeoutOf
      rw [hre, hto, hke]
    | closed _ =>
      obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2
      simp only [IpEvolvedState.forgetTimeout, hke]
    | own _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h2; exact hke

/-- The timeouts of the older reassemblies follow from the log too. -/
theorem ipNativeRoutedRuns_det_kept {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.kept4 = s2.kept4 ∧ s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six := by
  induction h1 generalizing s2 with
  | nil hi1 =>
    have hi2 := ipNativeRoutedRuns_nil_inv h2
    exact ⟨hi1.1.2.2.2.2.2.1.trans hi2.1.2.2.2.2.2.1.symm,
      hi1.1.1.trans hi2.1.1.symm, hi1.2.1.trans hi2.2.1.symm,
      hi1.2.2.1.trans hi2.2.2.1.symm, hi1.2.2.2.1.trans hi2.2.2.2.1.symm,
      hi1.2.2.2.2.1.fields.reasm_nil.trans hi2.2.2.2.2.1.fields.reasm_nil.symm,
      hi1.2.2.2.2.1.fields.held_none.trans hi2.2.2.2.2.1.fields.held_none.symm,
      hi1.2.2.2.2.2.1.trans hi2.2.2.2.2.2.1.symm⟩
  | snoc hprev1 hs1 ih =>
    obtain ⟨s0, hprev2, hs2⟩ := ipNativeRoutedRuns_snoc_inv h2
    obtain ⟨k, a, b, c, d, e, f, g⟩ := ih hprev2
    obtain ⟨_, p4, p6, pt, pl, _⟩ := ipNativeRoutedRuns_settings hprev1
    obtain ⟨_, r4, r6, rt, rl, _⟩ := ipNativeRoutedRuns_settings hprev2
    exact ⟨ipNativeRoutedStep_kept_det (pt.trans rt.symm) k e hs1 hs2,
      ipNativeRoutedStep_det (ipNativeRoutedRuns_specInv hprev1).1 (pt.trans rt.symm) (pl.trans rl.symm) k
        (p4.trans r4.symm) (p6.trans r6.symm) a b c d e f g hs1 hs2⟩

/-- A run's addresses, routes, open reassemblies, held key and IPv6 state follow from its log. -/
theorem ipNativeRoutedRuns_det {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six :=
  (ipNativeRoutedRuns_det_kept h1 h2).2

/-- So does the lifetime of every reassembly. -/
theorem ipNativeRoutedRuns_lifetime {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2)
    (k : Key) (first : Nat) : s1.lifetime k first = s2.lifetime k first := by
  have kept := (ipNativeRoutedRuns_det_kept h1 h2).1
  have same := (ipNativeRoutedRuns_settings h1).2.2.2.1.trans (ipNativeRoutedRuns_settings h2).2.2.2.1.symm
  cases k <;> simp only [IpEvolvedState.lifetime, IpEvolvedState.timeoutOf, kept, same]

theorem ipNativeRouted_overdue_runs {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState} {t : Nat}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.Overdue t → s2.Overdue t := by
  rintro ⟨k, r, hm, hu, hl⟩
  exact ⟨k, r, (ipNativeRoutedRuns_det h1 h2).2.2.2.2.1 ▸ hm, hu, by
    rw [← ipNativeRoutedRuns_lifetime h1 h2]; exact hl⟩

/-- A reassembly open after an event was open before it with the same first clock, or began
at the event's own time. -/
theorem ipNativeRoutedStep_opened {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hs : IpNativeRoutedStep c₀ st e st') {k : Key} {r : Reassembly} (hm : (k, r) ∈ st'.q.reasm) :
    (∃ old, (k, old) ∈ st.q.reasm ∧ old.first = r.first ∧ (old = r ∨ st.q.held = none)) ∨
      ipNativeRoutedTime c₀ e = some r.first := by
  cases e with
  | evolved ev => exact ipNativeEvolvedStep_opened hs.1 hm
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩
  | routedRedirect4 _ k0 _ _ _ _ =>
    cases k0 with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact .inl ⟨r, hm, rfl, .inl rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩
  | timed ev =>
    cases ev with
    | set ms => cases hs; exact .inl ⟨r, hm, rfl, .inl rfl⟩
    | closed k0 => obtain ⟨_, rfl⟩ := hs; exact .inl ⟨r, hm, rfl, .inl rfl⟩
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact takenStep_opened hst k r hm

theorem ipNativeRouted_overdue_mono {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st')
    (ht : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t) : st'.Overdue t → st.Overdue t := by
  rintro ⟨k, r, hm, hu, hl⟩
  rcases ipNativeRoutedStep_opened hs hm with ⟨old, was, first, same⟩ | began
  · refine ⟨k, old, was, ?_, ?_⟩
    · rcases same with rfl | held
      · exact hu
      · rintro ⟨n, z, done⟩
        have := hinv.2 k old n z was done
        rw [held] at this; cases this
    · have life := ipNativeRoutedStep_lifetime hs was
      rw [first] at life ⊢
      rw [← life]; exact hl
  · rcases ht with none | some'
    · rw [none] at began; cases began
    · rw [some', Option.some.injEq] at began; omega

private theorem ipNativeRouted_onTimeLog_snoc {l : List IpNativeRoutedEv} {e : IpNativeRoutedEv}
    {st : IpEvolvedState}
    (hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hnow : ∀ t, ipNativeRoutedTime c₀ e = some t → ¬ st.Overdue t) :
    RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [e]) := by
  intro pre e' post st0 t heq hpre ht0
  cases post with
  | nil =>
    obtain ⟨rfl, he⟩ := List.append_inj' heq (by simp)
    cases he
    exact fun hov => hnow t ht0 (ipNativeRouted_overdue_runs hpre hrun hov)
  | cons p ps =>
    have hsplit : pre ++ e' :: p :: ps = (pre ++ e' :: (p :: ps).dropLast) ++ [(p :: ps).getLast (by simp)] := by
      have h1 := List.dropLast_append_getLast (l := p :: ps) (List.cons_ne_nil p ps)
      calc pre ++ e' :: p :: ps
          = pre ++ e' :: ((p :: ps).dropLast ++ [(p :: ps).getLast (by simp)]) := by rw [h1]
        _ = (pre ++ e' :: (p :: ps).dropLast) ++ [(p :: ps).getLast (by simp)] := by simp [List.append_assoc]
    rw [hsplit] at heq
    obtain ⟨hl, _⟩ := List.append_inj' heq (by simp)
    exact hlog pre e' (p :: ps).dropLast st0 t hl hpre ht0

private theorem drain_routed_reasm :
    ∀ (n : Nat) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (t : Nat),
      st.q.reasm.length = n →
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      st.q.held = none →
      (∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      (∀ e ∈ st.q.reasm, t ≤ e.2.first + st.lifetime e.1 e.2.first) →
      ∃ ext st' T, t ≤ T ∧
        IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
        st'.q.reasm = [] ∧ st'.q.held = none ∧
        (∀ f ∈ st'.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l st t hlen hrun hlog hheld howed hdl
    by_cases hnil : st.q.reasm = []
    · exact ⟨[], st, t, le_refl _, by simpa using hrun, by simpa using hlog,
        fun _ h => by simp at h, fun _ h => by simp at h, hnil, hheld, howed⟩
    · obtain ⟨⟨k, r⟩, hmem, hmin⟩ := min_deadline_entry
        (fun e => e.2.first + st.lifetime e.1 e.2.first) st.q.reasm hnil
      set d := r.first + st.lifetime k r.first
      have htd : t ≤ d := hdl (k, r) hmem
      have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
        have := (ipNativeRoutedRuns_specInv hrun).2 e.1 e.2 m z he hf
        rw [hheld] at this; simp at this
      have hno : ¬ st.Overdue d := fun ⟨k1, r1, hm1, _, hl1⟩ => by
        have hle1 : d ≤ r1.first + st.lifetime k1 r1.first := hmin (k1, r1) hm1; omega
      have hstepEx : ∃ ev st1,
          IpNativeRoutedStep c₀ st ev st1 ∧
          (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
          ipNativeRoutedTime c₀ ev = some d ∧
          st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)) ∧
          st1.q.held = none ∧ (∀ f ∈ st1.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) := by
        cases hk : k with
        | v6 s dst id =>
          have hStep6 : Whole.Step (st.hostConfig c₀) ipChoices st.q
              (.expireReasm6 d k none)
              { st.q with reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)),
                          held := if st.q.held = some k then none else st.q.held } :=
            ⟨r, hmem, ⟨s, dst, id, hk⟩, by subst hk; exact le_refl _, hunf (k, r) hmem, trivial, by simp [Whole.State.owe]⟩
          exact ⟨.evolved (.normal (.expireReasm6 d k none)), _,
            ⟨⟨_, (Whole.hostStep_iff (by intro h; cases h)).2 hStep6, rfl⟩, rfl⟩,
            ⟨rfl, rfl⟩, rfl, by simp [hk], by simp [hheld], howed⟩
        | v4 s dst pr id =>
          have alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r := fun r' inside =>
            pairwise_unique_val (ipNativeRoutedRuns_specInv hrun).1 inside hmem
          have silent (quiet : r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
              ∃ z, r.zero = some z ∧ st.QuietEnd4 c₀ d z) : ∃ ev st1,
              IpNativeRoutedStep c₀ st ev st1 ∧ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
              ipNativeRoutedTime c₀ ev = some d ∧ st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)) ∧
              st1.q.held = none ∧ (∀ f ∈ st1.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) :=
            ⟨.orderedExpire4 d k [], _,
              ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem, Or.inl ⟨rfl, quiet⟩, rfl⟩,
              ⟨rfl, rfl⟩, rfl, rfl, by simp [hheld], by simpa using howed⟩
          rw [← hk]
          cases hz : r.zero with
          | none => exact silent (Or.inl hz)
          | some z =>
          cases hab : r.abandoned with
          | true => exact silent (Or.inr (Or.inl hab))
          | false =>
          by_cases hring : st.q.ring ≤ st.q.owed.length
          · exact silent (Or.inr (Or.inr (Or.inl hring)))
          by_cases taken : ∃ at_ : U64, at_.val = d ∧ (st.takenFor4 c₀ at_ z.invoking).v4.isSome = true
          · obtain ⟨at_, isD, taken⟩ := taken
            by_cases reply : ∃ fs, TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 c₀ at_ z.invoking)
                (selectRoute4 st.routes4 (wireSource4 z.invoking) at_) z fs
            · obtain ⟨fs, reply⟩ := reply
              refine ⟨_, _, expire4_owes_step hmem alone ⟨s, dst, pr, id, hk⟩ (by rw [isD]) (hunf (k, r) hmem)
                hz hab taken reply, ⟨rfl, rfl⟩, congrArg some isD, rfl, by simp [hheld], fun f inside => ?_⟩
              rcases List.mem_append.mp inside with old | new
              · exact howed f old
              · obtain ⟨_, _, _, _, _, _, sizes⟩ := reply; exact ⟨(sizes f new).1, (sizes f new).2.1⟩
            · exact silent (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inl ⟨at_, isD, taken, reply⟩))⟩)))
          · have free : ∀ at_ : U64, at_.val = d → (st.takenFor4 c₀ at_ z.invoking).v4 = none := fun at_ isD =>
              Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isD, some_⟩
            cases hloc : (st.hostConfig c₀).local4 (destination4 z.header) with
            | false => exact silent (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr ⟨free, Or.inl hloc⟩))⟩)))
            | true =>
              by_cases reply : ∃ fs, OrderedExpire4ReplyOk c₀ (st.hostConfig c₀) st.routes4 st.routes6 st.q.paths d z fs
              · obtain ⟨fs, reply⟩ := reply
                refine ⟨.orderedExpire4 d k fs, _,
                  ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem,
                    Or.inr ⟨z, hz, hab, by omega, hloc, reply⟩, rfl⟩,
                  ⟨rfl, rfl⟩, rfl, rfl, by simp [hheld], fun f inside => ?_⟩
                rcases List.mem_append.mp inside with old | new
                · exact howed f old
                · obtain ⟨_, _, _, _, _, _, sizes⟩ := reply; exact ⟨(sizes f new).1, (sizes f new).2.1⟩
              · exact silent (Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr ⟨free, Or.inr reply⟩))⟩)))
      obtain ⟨ev, st1, hst1, hown1, htm1, hre1, hhe1, how1⟩ := hstepEx
      have hrun1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
      have hlog1 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
        ipNativeRouted_onTimeLog_snoc hlog hrun (fun te hte => by rw [htm1, Option.some.injEq] at hte; subst hte; exact hno)
      have hlt : st1.q.reasm.length < n := by
        rw [← hlen, hre1]; exact List.length_filter_lt_length_iff_exists.mpr ⟨(k, r), hmem, by simp⟩
      obtain ⟨ext2, st', T, hdT, hrun2, hlog2, hown2, hfrom2, hre2, hhe2, how2⟩ :=
        ih st1.q.reasm.length hlt (l ++ [ev]) st1 d rfl hrun1 hlog1 hhe1 how1
          (fun e he => by
            rw [hre1] at he
            have was := (List.mem_filter.mp he).1
            rw [ipNativeRoutedStep_lifetime (r := e.2) hst1 was]
            exact hmin e was)
      refine ⟨ev :: ext2, st', T, le_trans htd hdT,
        by simpa [List.append_assoc] using hrun2, by simpa [List.append_assoc] using hlog2, ?_, ?_, hre2, hhe2, how2⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hown1; exact hown2 x hx'
      · intro x hx tx htx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time x = some d from htm1, Option.some.injEq] at htx; omega
        · exact le_trans htd (hfrom2 x hx' tx htx)

private theorem drain_routed_owed :
    ∀ (fs : List StackBoundary.Frame) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (T : Nat),
      st.q.owed = fs → st.q.reasm = [] → st.q.held = none →
      (∀ f ∈ fs, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      ∃ ext st',
        IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From T ext ∧
        st'.q.owed = [] ∧ st'.q.reasm = [] ∧ st'.q.held = none := by
  intro fs
  induction fs with
  | nil =>
    intro l st T how hre hhe _ hrun hlog
    exact ⟨[], st, by simpa using hrun, by simpa using hlog,
      fun _ h => by simp at h, fun _ h => by simp at h, how, hre, hhe⟩
  | cons f rest ih =>
    intro l st T hcons hre hhe hwire hrun hlog
    set cfg := st.hostConfig c₀
    set is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
    have hfW := hwire f List.mem_cons_self
    have hstepEx : ∃ ev st1,
        IpNativeRoutedStep c₀ st ev st1 ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
        ipNativeRoutedTime c₀ ev = some T ∧
        st1.q.owed = rest ∧ st1.q.reasm = [] ∧ st1.q.held = none := by
      by_cases hBig : is6 = true ∧
          min (st.q.cfg6 cfg).mtu6 (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) <
            f.bytes.length
      · exact ⟨.evolved (.normal (.outTooBig T f)), { st with q := { st.q with owed := rest } },
          ⟨⟨_, (Whole.hostStep_iff (by intro h; cases h)).2 ⟨rest, hcons, hBig.1, hBig.2, rfl⟩, rfl⟩, rfl⟩,
          ⟨rfl, rfl⟩, rfl, rfl, hre, hhe⟩
      · refine ⟨.evolved (.configuredOut T f), _,
          ⟨⟨rest, hcons, hfW.1, hfW.2, fun h6 => ?_, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, hre, hhe⟩
        have hle : f.bytes.length ≤ min (st.q.cfg6 cfg).mtu6
            (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) := by
          by_contra hlt; exact hBig ⟨h6, by omega⟩
        exact ⟨le_trans hle (Nat.min_le_left _ _), le_trans hle (Nat.min_le_right _ _)⟩
    obtain ⟨ev, st1, hst1, hown1, htm1, ho1, hr1, hh1⟩ := hstepEx
    have hrun1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
    have hlog1 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
      ipNativeRouted_onTimeLog_snoc hlog hrun (fun _ _ ⟨_, _, hm, _⟩ => by rw [hre] at hm; cases hm)
    obtain ⟨ext2, st', hrun2, hlog2, hown2, hfrom2, ho2, hr2, hh2⟩ :=
      ih (l ++ [ev]) st1 T ho1 hr1 hh1 (fun x hx => hwire x (List.mem_cons_of_mem _ hx)) hrun1 hlog1
    refine ⟨ev :: ext2, st', by simpa [List.append_assoc] using hrun2,
      by simpa [List.append_assoc] using hlog2, ?_, ?_, ho2, hr2, hh2⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hown1; exact hown2 x hx'
    · intro x hx tx htx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time x = some T from htm1, Option.some.injEq] at htx; omega
      · exact hfrom2 x hx' tx htx

theorem ipNativeRouted_recoverable_of_not_overdue {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (t : Nat) (hno : ¬ st.Overdue t) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  have hdl : ∀ e ∈ st.q.reasm, t ≤ e.2.first + st.lifetime e.1 e.2.first := by
    intro ⟨k, r⟩ hmem
    have hunf : ¬ ∃ m z, Finished r m z := fun ⟨m, z, hf⟩ => by
      have := (ipNativeRoutedRuns_specInv hrun).2 k r m z hmem hf; rw [hheld] at this; simp at this
    by_contra hlt; apply hno; exact ⟨k, r, hmem, hunf, by exact Nat.lt_of_not_le hlt⟩
  obtain ⟨ext1, st1, T, htT, hrun1, hlog1, hown1, hfrom1, hre1, hhe1, how1⟩ :=
    drain_routed_reasm st.q.reasm.length l st t rfl hrun hlog hheld howed hdl
  obtain ⟨ext2, st2, hrun2, hlog2, hown2, hfrom2, how2, hre2, hhe2⟩ :=
    drain_routed_owed st1.q.owed (l ++ ext1) st1 T rfl hre1 hhe1 how1 hrun1 hlog1
  refine ⟨ext1 ++ ext2, ?_, ?_, ⟨st2, by simpa [List.append_assoc] using hrun2, how2, hre2, hhe2⟩,
    by simpa [List.append_assoc] using hlog2⟩
  · intro x hx; rcases List.mem_append.mp hx with h1 | h2; exact hown1 x h1; exact hown2 x h2
  · intro x hx tx htx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hfrom1 x h1 tx htx
    · exact le_trans htT (hfrom2 x h2 tx htx)

theorem ipNativeRouted_step_keeps_entry {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    {k : Key} {r : Reassembly} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.first + st.lifetime k r.first < t)
    (hfrom : ∀ te, ipNativeRoutedTime c₀ e = some te → t ≤ te)
    (hnot : ∀ te, ipNativeRoutedTime c₀ e = some te → ¬ st.Overdue te) :
    (k, r) ∈ st'.q.reasm := by
  have untimed : ipNativeRoutedTime c₀ e = none := by
    cases time : ipNativeRoutedTime c₀ e with
    | none => rfl
    | some te => exact absurd ⟨k, r, hmem, hun, lt_of_lt_of_le hlate (hfrom te time)⟩ (hnot te time)
  cases e with
  | evolved ev => exact ipNativeEvolvedStep_untimed_keeps hinv hs.1 hmem hun hsound untimed
  | orderedExpire4 _ _ _ => cases untimed
  | routedRedirect4 => cases untimed
  | timed ev =>
    cases ev with
    | set ms => cases hs; exact hmem
    | closed k0 => obtain ⟨_, rfl⟩ := hs; exact hmem
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact takenStep_untimed_keeps hinv hst hmem hun hsound untimed

/-- Complete `OnTime` bridge for `ipNativeRoutedRfc`. -/
theorem ipNativeRouted_onTime_of_runs {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (hat : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro hrec0
  obtain ⟨ext0, _, hfrom0, ⟨⟨stf, hfinRun0, _, hreFin0, _⟩, hlogFin0⟩⟩ := hrec0
  have hlog0 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l := fun pre e post st' tx heq hpre htx =>
    hlogFin0 pre e (post ++ ext0) st' tx (by simp [heq, List.append_assoc]) hpre htx
  have hno0 : ¬ st0.Overdue t := by
    intro ⟨k, r, hm, hu, hlate⟩
    have hkeep : ∀ ex : List IpNativeRoutedEv, (∃ rest, ext0 = ex ++ rest) →
        ∀ st', IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ ex) st' →
          (k, r) ∈ st'.q.reasm ∧ st'.lifetime k r.first = st0.lifetime k r.first := by
      intro ex
      induction ex using List.reverseRecOn with
      | nil =>
        intro _ st' h'; rw [List.append_nil] at h'
        exact ⟨(ipNativeRoutedRuns_det hrun0 h').2.2.2.2.1 ▸ hm, (ipNativeRoutedRuns_lifetime hrun0 h' k r.first).symm⟩
      | append_singleton ex0 e ih =>
        intro ⟨rest, hext⟩ st' h'; rw [← List.append_assoc] at h'
        obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
        obtain ⟨hk1, life⟩ := ih ⟨e :: rest, by rw [hext]; simp⟩ st1 h1
        refine ⟨?_, (ipNativeRoutedStep_lifetime hs1 hk1).trans life⟩
        exact ipNativeRouted_step_keeps_entry (ipNativeRoutedRuns_specInv h1) hs1 hk1 hu
          (hsound0 k r hm hu) (by rw [life]; exact hlate) (fun te hte => hfrom0 e (by rw [hext]; simp) te hte)
          (fun te hte => hlogFin0 (l ++ ex0) e rest st1 te (by rw [hext]; simp [List.append_assoc]) h1 hte)
    have := (hkeep ext0 ⟨[], by simp⟩ stf hfinRun0).1
    rw [hreFin0] at this; cases this
  have hExt : ∀ (es' : List IpNativeRoutedEv) (st' : IpEvolvedState),
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es') st' →
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es' →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ es') ∧ ¬ st'.Overdue t := by
    intro es'
    induction es' using List.reverseRecOn with
    | nil =>
      intro st' h' _; rw [List.append_nil] at h' ⊢
      exact ⟨hlog0, fun hov => hno0 (ipNativeRouted_overdue_runs h' hrun0 hov)⟩
    | append_singleton es1 e ih =>
      intro st' h' hat'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipNativeRoutedRuns_snoc_inv h'
      obtain ⟨hlog1, hno1⟩ := ih st1 h1 (fun x hx => hat' x (List.mem_append_left _ hx))
      have heAt : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t := by
        cases hte : ipNativeRoutedTime c₀ e with
        | none => exact Or.inl rfl
        | some te => exact Or.inr (congrArg some (hat' e (List.mem_append_right _ (by simp)) te hte))
      refine ⟨by rw [← List.append_assoc]; exact ipNativeRouted_onTimeLog_snoc hlog1 h1 (fun te hte => by
        rcases heAt with hn | hs
        · rw [hn] at hte; cases hte
        · rw [hs, Option.some.injEq] at hte; subst hte; exact hno1),
        fun hov => hno1 (ipNativeRouted_overdue_mono (ipNativeRoutedRuns_specInv h1) hs1 heAt hov)⟩
  obtain ⟨hlog, hno⟩ := hExt es st hrun hat
  exact ipNativeRouted_recoverable_of_not_overdue hrun hlog hheld howed t hno

end RoutedRunTheory

#print axioms ipNativeRoutedRuns_nil_inv
#print axioms ipNativeRoutedRuns_snoc_inv
#print axioms ipNativeEvolvedRuns_toRouted
#print axioms ipNativeRoutedStep_specInv
#print axioms ipNativeRoutedRuns_specInv
#print axioms ipNativeRoutedStep_settings
#print axioms ipNativeRoutedRuns_lifetime
#print axioms ipNativeRoutedRuns_det
#print axioms ipNativeRouted_overdue_runs
#print axioms ipNativeRouted_overdue_mono
#print axioms ipNativeRouted_recoverable_of_not_overdue
#print axioms ipNativeRouted_onTime_of_runs

end StackGlue.Poll
