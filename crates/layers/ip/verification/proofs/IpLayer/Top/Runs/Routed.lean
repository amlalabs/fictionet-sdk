import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.EvolvedStep

/-! The runs of IP's rules (`ipNativeRoutedRfc`): the log decides the settings, the open
reassemblies and the addresses of the state it leads to. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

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

theorem ipNativeRoutedStep_specInv {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeRoutedStep c₀ st e st') :
    IpLayerRuns.SpecInv st'.q := by
  cases e with
  | evolved ev => exact ipEvolvedStep_specInv hinv hs.1
  | orderedExpire4 _ k _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | inHost => obtain ⟨_, _, move, rfl⟩ := hs.inside; exact (takenStep_specInv (by exact hinv) move.step :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact hinv
    | some k0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact IpLayerRuns.specInv_remove hinv k0 rfl rfl

theorem ipNativeRoutedRuns_specInv {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.2.2.1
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
  | .evolved ev => ev.timeout4After old
  | _ => old

/-- What each event writes to the settings. -/
theorem ipNativeRoutedStep_settings {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hs : IpNativeRoutedStep c₀ st e st') :
    st'.anyIp = e.anyIpAfter st.anyIp ∧ st'.groups4 = e.groups4After st.groups4 ∧
      st'.groups6 = e.groups6After st.groups6 ∧
      st'.timeout4 = e.timeout4After st.timeout4 := by
  cases e with
  | evolved ev => exact ipEvolvedStep_settings hs.1
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | inHost => obtain ⟨_, _, -, rfl⟩ := hs.inside; exact ⟨rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- The settings of a run's state are those its events wrote, one after another, from the
start's. -/
theorem ipNativeRoutedRuns_settings {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) :
    st.anyIp = l.foldl IpNativeRoutedEv.anyIpAfter c₀.any_ip ∧
      st.groups4 = l.foldl IpNativeRoutedEv.groups4After g4 ∧
      st.groups6 = l.foldl IpNativeRoutedEv.groups6After g6 ∧
      st.timeout4 = l.foldl IpNativeRoutedEv.timeout4After c₀.reassembly_timeout_ms := by
  induction h with
  | nil hi =>
    obtain ⟨_, a, b, c, _, d, _⟩ := hi.1
    exact ⟨a, b, c, d⟩
  | snoc _ hs ih =>
    obtain ⟨a, b, c, d⟩ := ipNativeRoutedStep_settings hs
    obtain ⟨a', b', c', d'⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [a, a'], by rw [b, b'], by rw [c, c'], by rw [d, d']⟩

/-- Every routed step preserves the reassembly slot count `q.slots`. -/
theorem ipNativeRoutedStep_slots {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hs : IpNativeRoutedStep c₀ st e st') : st'.q.slots = st.q.slots := by
  cases e with
  | evolved _ => exact ipEvolvedStep_slots hs.1
  | inHost => obtain ⟨_, _, move, rfl⟩ := hs.inside; exact (takenStep_slots move.step :)
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
    | some _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl

/-- Every state reached by a routed run has the starting reassembly slot count `six₀.slots`. -/
theorem ipNativeRoutedRuns_slots {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (h : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) : st.q.slots = six₀.slots := by
  induction h with
  | nil hi => exact hi.2.2.2.2.2.2.2.1.2.2.2.2
  | snoc _ hs ih => exact (ipNativeRoutedStep_slots hs).trans ih

private theorem ipNativeRoutedStep_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpNativeRoutedEv}
    (hpw : s1.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hlb : s1.q.loopback = s2.q.loopback) (hto4 : s1.q.timeout4 = s2.q.timeout4)
    (hqg : s1.q.gateway4 = s2.q.gateway4) (hslots : s1.q.slots = s2.q.slots)
    (hg4 : s1.groups4 = s2.groups4) (hg6 : s1.groups6 = s2.groups6)
    (hgw : s1.gateway4 = s2.gateway4) (he4 : s1.addrs4 = s2.addrs4)
    (hr4 : s1.routes4 = s2.routes4) (hr6 : s1.routes6 = s2.routes6)
    (hre : s1.q.reasm = s2.q.reasm) (hhe : s1.q.held = s2.q.held) (hsi : s1.q.six = s2.q.six)
    (h1 : IpNativeRoutedStep c₀ s1 e s1') (h2 : IpNativeRoutedStep c₀ s2 e s2') :
    s1'.gateway4 = s2'.gateway4 ∧ s1'.addrs4 = s2'.addrs4 ∧
    s1'.routes4 = s2'.routes4 ∧ s1'.routes6 = s2'.routes6 ∧
    s1'.q.reasm = s2'.q.reasm ∧ s1'.q.held = s2'.q.held ∧ s1'.q.six = s2'.q.six ∧
    s1'.q.loopback = s2'.q.loopback ∧ s1'.q.timeout4 = s2'.q.timeout4 ∧
    s1'.q.gateway4 = s2'.q.gateway4 := by
  cases e with
  | evolved ev => exact ipEvolvedStep_det hpw hlb hto4 hqg hslots hg4 hg6 hgw he4 hr4 hr6 hre hhe hsi h1.1 h2.1
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi, hlb, hto4, hqg⟩
  | inHost _ ev =>
    obtain ⟨_, _, one, rfl⟩ := h1.inside; obtain ⟨_, _, two, rfl⟩ := h2.inside
    have det := ipEvolved_takenStep_det
      (fun reads => by
        rw [show s1.hostConfig c₀ = s2.hostConfig c₀ from ipEvolved_hostConfig_congr hg4 hg6 hgw he4 hsi hlb hto4 hqg]
        cases ev <;> first | rfl | exact absurd reads (by simp [IpLayerRuns.TouchesReasm]))
      (by exact hpw) (by exact hre) (by exact hhe) (by exact hslots) (by exact hsi) (by exact hlb) (by exact hto4)
      (by exact hqg) one.step two.step
    exact ⟨hgw, he4, hr4, hr6, det⟩
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
      exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
    | some k0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
      exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi, hlb, hto4, hqg⟩

/-- A run's addresses, routes, open reassemblies, held key, IPv6 state, loopback setting and
reassembly timeout follow from its log. -/
theorem ipNativeRoutedRuns_det_all {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six ∧
    s1.q.loopback = s2.q.loopback ∧ s1.q.timeout4 = s2.q.timeout4 ∧
    s1.q.gateway4 = s2.q.gateway4 := by
  induction h1 generalizing s2 with
  | nil hi1 =>
    have hi2 := ipNativeRoutedRuns_nil_inv h2
    exact ⟨hi1.1.1.trans hi2.1.1.symm, hi1.2.1.trans hi2.2.1.symm,
      hi1.2.2.1.trans hi2.2.2.1.symm, hi1.2.2.2.2.1.trans hi2.2.2.2.2.1.symm,
      hi1.2.2.2.2.2.2.1.fields.reasm_nil.trans hi2.2.2.2.2.2.2.1.fields.reasm_nil.symm,
      hi1.2.2.2.2.2.2.1.fields.held_none.trans hi2.2.2.2.2.2.2.1.fields.held_none.symm,
      hi1.2.2.2.2.2.2.2.1.1.trans hi2.2.2.2.2.2.2.2.1.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.2.1.trans hi2.2.2.2.2.2.2.2.1.2.2.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.2.2.1.trans hi2.2.2.2.2.2.2.2.1.2.2.2.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.1.trans hi2.2.2.2.2.2.2.2.1.2.1.symm⟩
  | snoc hprev1 hs1 ih =>
    obtain ⟨s0, hprev2, hs2⟩ := ipNativeRoutedRuns_snoc_inv h2
    obtain ⟨a, b, c, d, e, f, g, lb, tm, qg⟩ := ih hprev2
    obtain ⟨_, p4, p6, _⟩ := ipNativeRoutedRuns_settings hprev1
    obtain ⟨_, r4, r6, _⟩ := ipNativeRoutedRuns_settings hprev2
    exact ipNativeRoutedStep_det (ipNativeRoutedRuns_specInv hprev1).1 lb tm qg
      ((ipNativeRoutedRuns_slots hprev1).trans (ipNativeRoutedRuns_slots hprev2).symm)
      (p4.trans r4.symm) (p6.trans r6.symm) a b c d e f g hs1 hs2

/-- A run's addresses, routes, open reassemblies, held key and IPv6 state follow from its log. -/
theorem ipNativeRoutedRuns_det {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six :=
  let all := ipNativeRoutedRuns_det_all h1 h2
  ⟨all.1, all.2.1, all.2.2.1, all.2.2.2.1, all.2.2.2.2.1, all.2.2.2.2.2.1, all.2.2.2.2.2.2.1⟩

theorem ipNativeRouted_overdue_runs {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState} {t : Nat}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1)
    (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.q.Overdue t → s2.q.Overdue t :=
  ipEvolved_overdue_congr (ipNativeRoutedRuns_det h1 h2).2.2.2.2.1

/-- A log on time stays so with an event before which nothing was overdue at its time. -/
theorem ipNativeRouted_onTimeLog_snoc {l : List IpNativeRoutedEv} {e : IpNativeRoutedEv}
    {st : IpEvolvedState}
    (hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hrun : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hnow : ∀ t, ipNativeRoutedTime c₀ e = some t → ¬ st.q.Overdue t) :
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

#print axioms ipNativeRoutedRuns_specInv
#print axioms ipNativeRoutedRuns_settings
#print axioms ipNativeRoutedRuns_det_all
#print axioms ipNativeRouted_overdue_runs

end IpLayerTop
