import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Top.Runs.EvolvedStep

/-! Pure run theory for `ipEvolvedRfc`: run inversion, `SpecInv`, determinism
(`ipEvolvedRuns_det`), `Overdue` monotonicity, `step_keeps_entry`, exact
`Recoverable ↔ EvolvedOnTimeLog ∧ ¬ Overdue`, `OnTime` and `Finished`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

theorem ipEvolvedRuns_nil_inv {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ [] st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st := by
  generalize hl : ([] : List IpEvolvedEv) = l at h
  cases h with
  | nil hi => exact hi
  | snoc => simp at hl

theorem ipEvolvedRuns_snoc_inv {l : List IpEvolvedEv} {e : IpEvolvedEv} {st' : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [e]) st') :
    ∃ st, IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st ∧ IpEvolvedStep c₀ st e st' := by
  generalize hl : l ++ [e] = L at h
  cases h with
  | nil => simp at hl
  | @snoc log s0 s1 e0 h0 hs =>
    obtain ⟨rfl, he⟩ := List.append_inj' hl (by simp)
    cases he; exact ⟨s0, h0, hs⟩

theorem ipEvolvedRuns_specInv {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.2.2.1
  | snoc _ hs ih => exact ipEvolvedStep_specInv ih hs

/-- An event with a time of its own is no setting call, and leaves every setting as it was. -/
theorem ipEvolvedTime_not_setting {e : IpEvolvedEv} {t : Nat} (timed : ipEvolvedTime c₀ e = some t)
    (ev : IpSettingEv) : e ≠ .setting ev := fun same => by subst same; cases timed

/-- The settings of a run's state: `any_ip`, the groups and the IPv4 reassembly timeout are
those its events wrote, one after another, from the start's. -/
theorem ipEvolvedRuns_settings {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) :
    st.anyIp = l.foldl IpEvolvedEv.anyIpAfter c₀.any_ip ∧
      st.groups4 = l.foldl IpEvolvedEv.groups4After g4 ∧
      st.groups6 = l.foldl IpEvolvedEv.groups6After g6 ∧
      st.timeout4 = l.foldl IpEvolvedEv.timeout4After c₀.reassembly_timeout_ms := by
  induction h with
  | nil hi =>
    obtain ⟨_, a, b, c, d, _⟩ := hi.1
    exact ⟨a, b, c, d⟩
  | snoc _ hs ih =>
    obtain ⟨a, b, c, d⟩ := ipEvolvedStep_settings hs
    obtain ⟨a', b', c', d'⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [a, a'], by rw [b, b'], by rw [c, c'], by rw [d, d']⟩

private theorem ipEvolvedRuns_slots {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) : st.q.slots = six₀.slots := by
  induction h with
  | nil hi => exact hi.2.2.2.2.2.2.2.1.2.2.2.2
  | snoc _ hs ih => exact (ipEvolvedStep_slots hs).trans ih

/-- `ipEvolvedRuns_det`, with the loopback setting and IPv4 reassembly timeout of the RFC
state too. -/
theorem ipEvolvedRuns_det_all {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six ∧
    s1.q.loopback = s2.q.loopback ∧ s1.q.timeout4 = s2.q.timeout4 ∧
    s1.q.gateway4 = s2.q.gateway4 := by
  induction h1 generalizing s2 with
  | nil hi1 =>
    have hi2 := ipEvolvedRuns_nil_inv h2
    exact ⟨hi1.1.1.trans hi2.1.1.symm, hi1.2.1.trans hi2.2.1.symm,
      hi1.2.2.1.trans hi2.2.2.1.symm, hi1.2.2.2.2.1.trans hi2.2.2.2.2.1.symm,
      hi1.2.2.2.2.2.2.1.fields.reasm_nil.trans hi2.2.2.2.2.2.2.1.fields.reasm_nil.symm,
      hi1.2.2.2.2.2.2.1.fields.held_none.trans hi2.2.2.2.2.2.2.1.fields.held_none.symm,
      hi1.2.2.2.2.2.2.2.1.1.trans hi2.2.2.2.2.2.2.2.1.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.2.1.trans hi2.2.2.2.2.2.2.2.1.2.2.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.2.2.1.trans hi2.2.2.2.2.2.2.2.1.2.2.2.1.symm,
      hi1.2.2.2.2.2.2.2.1.2.1.trans hi2.2.2.2.2.2.2.2.1.2.1.symm⟩
  | snoc hprev1 hs1 ih =>
    obtain ⟨s0, hprev2, hs2⟩ := ipEvolvedRuns_snoc_inv h2
    obtain ⟨a, b, c, d, e, f, g, lb, tm, qg⟩ := ih hprev2
    obtain ⟨_, p4, p6, _⟩ := ipEvolvedRuns_settings hprev1
    obtain ⟨_, r4, r6, _⟩ := ipEvolvedRuns_settings hprev2
    exact ipEvolvedStep_det (ipEvolvedRuns_specInv hprev1).1 lb tm qg
      ((ipEvolvedRuns_slots hprev1).trans (ipEvolvedRuns_slots hprev2).symm)
      (p4.trans r4.symm) (p6.trans r6.symm) a b c d e f g hs1 hs2

/-- Every evolved run's effective addresses, routes, reassembly table, held key, and
IPv6 state are uniquely determined by its log. -/
theorem ipEvolvedRuns_det {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.gateway4 = s2.gateway4 ∧ s1.addrs4 = s2.addrs4 ∧
    s1.routes4 = s2.routes4 ∧ s1.routes6 = s2.routes6 ∧
    s1.q.reasm = s2.q.reasm ∧ s1.q.held = s2.q.held ∧ s1.q.six = s2.q.six := by
  obtain ⟨a, b, c, d, e, f, g, _⟩ := ipEvolvedRuns_det_all h1 h2
  exact ⟨a, b, c, d, e, f, g⟩

theorem ipEvolved_overdue_runs {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState} {t : Nat}
    (h1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.q.Overdue t → s2.q.Overdue t :=
  ipEvolved_overdue_congr (ipEvolvedRuns_det h1 h2).2.2.2.2.1

theorem ipEvolved_overdue_mono {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (hs : IpEvolvedStep c₀ st e st')
    (ht : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t := by
  intro hov
  cases e with
  | normal ev =>
    obtain ⟨⟨_, q', ⟨any, -⟩, rfl⟩, -⟩ := hs
    by_cases hr : ev.Reconfig
    · exact ipEvolved_overdue_congr (s1 := { st with q := q' }) (s2 := st)
        (Whole.HostStepAnyIds4.reconfig_frame any hr).1 hov
    · obtain ⟨q₁, hst, rfl⟩ := any
      exact IpLayerRuns.overdue_mono (q := { st.q with sent4 := [] }) (q' := q₁) ((Whole.hostStep_iff hr).1 hst) ht hov
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, ⟨⟨q', hst, rfl⟩, -⟩, rfl⟩ := hs
    exact IpLayerRuns.overdue_mono (q := { st.q with sent4 := [] }) (q' := q') hst ht hov
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, _, ⟨⟨q', hst, rfl⟩, -⟩, rfl⟩ := hs
    exact takenStep_overdue (q := { st.q with sent4 := [] }) (q' := q') hst ht hov
  | routedWrap4 _ _ _ _ _ =>
    exact ipEvolved_overdue_congr (ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1 hov
  | routedWrap6 _ _ _ _ =>
    exact ipEvolved_overdue_congr (ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1 hov
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | setting _ => exact ipEvolved_overdue_congr (IpSettingStep.kept hs).reasm hov
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨k, r, hm, hu, hl⟩ := hov
    exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ipEvolved_overdue_congr rfl hov

private theorem list_snoc_split {α : Type} {l pre : List α} {e ev x : α} {xs : List α}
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

theorem ipEvolved_onTimeLog_snoc {l : List IpEvolvedEv} {e : IpEvolvedEv} {st : IpEvolvedState}
    (hlog : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hrun : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (he : ∀ t, ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t) :
    EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [e]) := by
  intro pre ev post st0 t hEq hpre ht
  cases post with
  | nil =>
    have hEq' : l ++ [e] = pre ++ [ev] := hEq
    obtain ⟨hl, hev⟩ := List.append_inj' hEq' (by simp)
    have hev' : e = ev := by simpa using hev
    subst hl; subst hev'
    exact fun hov => he t ht (ipEvolved_overdue_runs hpre hrun hov)
  | cons x xs =>
    obtain ⟨mid, hmid, _⟩ := list_snoc_split hEq
    exact hlog pre ev mid st0 t hmid hpre ht

theorem ipEvolved_onTimeLog_prefix {l ext : List IpEvolvedEv}
    (h : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext)) :
    EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l := fun pre e post st t hEq hpre ht =>
  h pre e (post ++ ext) st t (by rw [hEq]; simp [List.append_assoc]) hpre ht

theorem ipEvolved_step_keeps_entry {st st' : IpEvolvedState} {e : IpEvolvedEv}
    {k : Key} {r : Reassembly} {t : Nat}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpEvolvedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (hlate : r.deadline < t)
    (hfrom : ∀ te, ipEvolvedTime c₀ e = some te → t ≤ te)
    (hnot : ∀ te, ipEvolvedTime c₀ e = some te → ¬ st.q.Overdue te) :
    (k, r) ∈ st'.q.reasm := by
  cases e with
  | normal ev =>
    obtain ⟨⟨_, _, ⟨any, -⟩, rfl⟩, -⟩ := hs
    by_cases hr : ev.Reconfig
    · rw [(Whole.HostStepAnyIds4.reconfig_frame any hr).1]; exact hmem
    · obtain ⟨q₁, hst, rfl⟩ := any
      exact IpLayerRuns.step_keeps_entry (q := { st.q with sent4 := [] }) (q' := q₁) hinv
        ((Whole.hostStep_iff hr).1 hst) hmem hun hsound hlate hfrom hnot
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, ⟨⟨q', hst, rfl⟩, -⟩, rfl⟩ := hs
    exact IpLayerRuns.step_keeps_entry (q := { st.q with sent4 := [] }) (q' := q') hinv hst hmem hun hsound hlate
      hfrom hnot
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, _, ⟨⟨q', hst, rfl⟩, -⟩, rfl⟩ := hs
    exact takenStep_keeps_entry (q := { st.q with sent4 := [] }) (q' := q') hinv hst hmem hun hsound hlate
      hfrom hnot
  | routedWrap4 _ _ _ _ _ =>
    rw [(ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1]; exact hmem
  | routedWrap6 _ _ _ _ =>
    rw [(ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1]; exact hmem
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact hmem
  | setting _ => rw [(IpSettingStep.kept hs).reasm]; exact hmem
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact hmem
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact hmem
  | configuredExpire4 now _ _ =>
    exfalso; have hle := hfrom now rfl
    exact hnot now rfl ⟨k, r, hmem, hun, by omega⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmem

/-- A recoverable evolved log kept all prior reassembly deadlines and has no
unfinished sound slot currently overdue at `t`. -/
theorem ipEvolved_not_overdue_of_recoverable {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hsound : ∀ k r, (k, r) ∈ st.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (t : Nat) (hrec : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t) :
    EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l ∧ ¬ st.q.Overdue t := by
  obtain ⟨ext, _, hfrom, ⟨⟨stf, hrunf, _, hreasmf, _⟩, hlogf⟩⟩ := hrec
  refine ⟨ipEvolved_onTimeLog_prefix hlogf, fun ⟨k, r, hm, hu, hlate⟩ => ?_⟩
  have hkeep : ∀ ex : List IpEvolvedEv, (∃ rest, ext = ex ++ rest) →
      ∀ st', IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ex) st' → (k, r) ∈ st'.q.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ st' h'; rw [List.append_nil] at h'
      rw [← (ipEvolvedRuns_det hrun h').2.2.2.2.1]; exact hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ st' h'; rw [← List.append_assoc] at h'
      obtain ⟨st0, h0, hs0⟩ := ipEvolvedRuns_snoc_inv h'
      have hk0 := ih ⟨e :: rest, by rw [hext]; simp⟩ st0 h0
      exact ipEvolved_step_keeps_entry (ipEvolvedRuns_specInv h0) hs0 hk0 hu
        (hsound k r hm hu) hlate (fun te hte => hfrom e (by rw [hext]; simp) te hte)
        (fun te hte => hlogf (l ++ ex0) e rest st0 te (by rw [hext]; simp [List.append_assoc]) h0 hte)
  have := hkeep ext ⟨[], by simp⟩ stf hrunf
  rw [hreasmf] at this; cases this

private theorem min_deadline_entry :
    ∀ (l : List (Key × Reassembly)), l ≠ [] →
      ∃ e ∈ l, ∀ x ∈ l, e.2.deadline ≤ x.2.deadline
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := min_deadline_entry (b :: rest) (by simp)
    by_cases hle : a.2.deadline ≤ m.2.deadline
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

private theorem drain_evolved_reasm :
    ∀ (n : Nat) (l : List IpEvolvedEv) (st : IpEvolvedState) (t : Nat),
      st.q.reasm.length = n →
      IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st →
      EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      st.q.held = none →
      (∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      (∀ e ∈ st.q.reasm, t ≤ e.2.deadline) →
      ∃ ext st' T, t ≤ T ∧
        IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
        st'.q.reasm = [] ∧ st'.q.held = none ∧
        (∀ f ∈ st'.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l st t hlen hrun hlog hheld howed hdl
    by_cases hnil : st.q.reasm = []
    · exact ⟨[], st, t, le_refl _, by simpa using hrun, by simpa using hlog,
        (fun _ h => by cases h), (fun _ h => by cases h), hnil, hheld, howed⟩
    · obtain ⟨⟨k, r⟩, hmem, hmin⟩ := min_deadline_entry st.q.reasm hnil
      set d := r.deadline
      have htd : t ≤ d := hdl (k, r) hmem
      have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
        have := (ipEvolvedRuns_specInv hrun).2 e.1 e.2 m z he hf
        rw [hheld] at this; simp at this
      have hno : ¬ st.q.Overdue d := fun ⟨k1, r1, hm1, _, hl1⟩ => by
        have hle1 : d ≤ r1.deadline := hmin (k1, r1) hm1
        omega
      have hstepEx : ∃ ev st1,
          IpEvolvedStep c₀ st ev st1 ∧
          (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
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
            · obtain ⟨_, _, _, _, _, _, _, _, hfw⟩ := hok; exact ⟨(hfw f h2).1, (hfw f h2).2.1⟩
          · have hSil : r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
                ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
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
                      exact Or.inr (Or.inr (Or.inr ⟨z, rfl, Or.inr fun ⟨fs, hfs⟩ =>
                        hRep ⟨z, fs, hz, hab, by omega, hloc, hfs⟩⟩))
            exact ⟨.configuredExpire4 d k [], _,
              ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem,
                Or.inl ⟨rfl, hSil⟩, rfl⟩,
              ⟨rfl, rfl⟩, rfl, by simp [hk], by simp [hheld], by simpa using howed⟩
      obtain ⟨ev, st1, hst1, hown1, htm1, hre1, hhe1, how1⟩ := hstepEx
      have hrun1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
      have hlog1 : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
        ipEvolved_onTimeLog_snoc hlog hrun (fun te hte => by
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
        · rw [show (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).time x = some d from htm1,
            Option.some.injEq] at htx; omega
        · exact le_trans htd (hfrom2 x hx' tx htx)

private theorem drain_evolved_owed :
    ∀ (fs : List StackBoundary.Frame) (l : List IpEvolvedEv) (st : IpEvolvedState) (T : Nat),
      st.q.owed = fs → st.q.reasm = [] → st.q.held = none →
      (∀ f ∈ fs, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) →
      IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st →
      EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      ∃ ext st',
        IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ext) st' ∧
        EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Own e) ∧
        (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).From T ext ∧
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
        IpEvolvedStep c₀ st ev st1 ∧
        (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧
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
    have hrun1 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st1 := .snoc hrun hst1
    have hlog1 : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
      ipEvolved_onTimeLog_snoc hlog hrun (fun _ _ ⟨_, _, hm, _⟩ => by rw [hre] at hm; cases hm)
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
      · rw [show (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).time x = some T from htm1,
          Option.some.injEq] at htx; omega
      · exact hfrom2 x hx' tx htx

/-- Any evolved state with no held slot, wire-bounded owed frames, an on-time log, and
no overdue reassembly at `t` is recoverable from `t`. -/
theorem ipEvolved_recoverable_of_not_overdue {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hlog : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) (t : Nat)
    (hno : ¬ st.q.Overdue t) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
    have := (ipEvolvedRuns_specInv hrun).2 e.1 e.2 m z he hf
    rw [hheld] at this; simp at this
  have hdl : ∀ e ∈ st.q.reasm, t ≤ e.2.deadline := fun e he => by
    by_contra hlt
    exact hno ⟨e.1, e.2, he, hunf e he, by omega⟩
  obtain ⟨ext1, st1, T, htT, hrun1, hlog1, hown1, hfrom1, hre1, hhe1, how1⟩ :=
    drain_evolved_reasm st.q.reasm.length l st t rfl hrun hlog hheld howed hdl
  obtain ⟨ext2, st2, hrun2, hlog2, hown2, hfrom2, ho2, hr2, hh2⟩ :=
    drain_evolved_owed st1.q.owed (l ++ ext1) st1 T rfl hre1 hhe1 how1 hrun1 hlog1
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

/-- Extending an evolved run by events all at `t` preserves `OnTime` whenever the
resulting state has no held slot and wire-bounded owed frames. -/
theorem ipEvolved_onTime_of_runs {l es : List IpEvolvedEv} {st0 st : IpEvolvedState} {t : Nat}
    (hrun0 : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (hheld : st.q.held = none)
    (howed : ∀ f ∈ st.q.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0)
    (hat : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  intro hrec
  obtain ⟨hlog0, hno0⟩ := ipEvolved_not_overdue_of_recoverable hrun0 hsound0 t hrec
  have hExt : ∀ (es' : List IpEvolvedEv) (st' : IpEvolvedState),
      IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es') st' →
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' →
      EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ es') ∧
        ¬ st'.q.Overdue t := by
    intro es'
    induction es' using List.reverseRecOn with
    | nil =>
      intro st' h' _
      rw [List.append_nil] at h' ⊢
      exact ⟨hlog0, fun hov => hno0 (ipEvolved_overdue_runs h' hrun0 hov)⟩
    | append_singleton es1 e ih =>
      intro st' h' hat'; rw [← List.append_assoc] at h'
      obtain ⟨st1, h1, hs1⟩ := ipEvolvedRuns_snoc_inv h'
      obtain ⟨hlog1, hno1⟩ := ih st1 h1 (fun x hx => hat' x (List.mem_append_left _ hx))
      have heAt : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t := by
        cases hte : ipEvolvedTime c₀ e with
        | none => exact Or.inl rfl
        | some te =>
          exact Or.inr (congrArg some (hat' e (List.mem_append_right _ (by simp)) te hte))
      refine ⟨by rw [← List.append_assoc]; exact ipEvolved_onTimeLog_snoc hlog1 h1 (fun te hte => by
        rcases heAt with hn | hs
        · rw [hn] at hte; cases hte
        · rw [hs, Option.some.injEq] at hte; subst hte; exact hno1),
        fun hov => hno1 (ipEvolved_overdue_mono hs1 heAt hov)⟩
  obtain ⟨hlog, hno⟩ := hExt es st hrun hat
  exact ipEvolved_recoverable_of_not_overdue hrun hlog hheld howed t hno

/-- When nothing is owed and no reassembly is open or held, an on-time log is finished. -/
theorem ipEvolved_finished_of_nil {l : List IpEvolvedEv} {st : IpEvolvedState}
    (hrun : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st)
    (hlog : EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (howed : st.q.owed = []) (hreasm : st.q.reasm = []) (hheld : st.q.held = none) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Finished l :=
  ⟨⟨st, hrun, howed, hreasm, hheld⟩, hlog⟩

end EvolvedRunTheory

end StackGlue.Poll
