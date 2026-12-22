import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import StackProofs.Top.Glue.PollEntryIpTakenRuns

/-! Pure run theory for `ipEvolvedRfc`: run inversion, `SpecInv`, determinism
(`ipEvolvedRuns_det`), `Overdue` monotonicity, `step_keeps_entry`, exact
`Recoverable ↔ EvolvedOnTimeLog ∧ ¬ Overdue`, `OnTime`, `Finished`, and lifting
of frozen `Whole.HostStep` logs (`ipEvolved_runs_of_normal`, `ipEvolved_kept_of_normal`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}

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

theorem ipEvolvedStep_routedWrap4_frame_fields
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)} {evictedRedirect : Bool}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redirBefore evictedRedirect) st') :
    st'.gateway4 = st.gateway4 ∧ st'.addrs4 = st.addrs4 ∧
    st'.routes4 = st.routes4 ∧ st'.routes6 = st.routes6 ∧
    st'.q.reasm = st.q.reasm ∧ st'.q.held = st.q.held ∧ st'.q.six = st.q.six := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, hbr⟩ := hs
  rcases hbr with ⟨_, ⟨transient, hst, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨transient, hst, rfl⟩, _, _, rfl⟩
  all_goals
    obtain ⟨_, hfacts⟩ := Whole.step_send4_facts hst
    have htr := hfacts.state_eq
    dsimp only at htr
    rw [htr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ipEvolvedStep_routedWrap6_frame_fields
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (hs : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.gateway4 = st.gateway4 ∧ st'.addrs4 = st.addrs4 ∧
    st'.routes4 = st.routes4 ∧ st'.routes6 = st.routes6 ∧
    st'.q.reasm = st.q.reasm ∧ st'.q.held = st.q.held ∧ st'.q.six = st.q.six := by
  obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, hst, rfl⟩, rfl⟩ := hs
  obtain ⟨_, _, hfacts⟩ := Whole.step_send6_facts hst
  have htr := hfacts.state_eq
  dsimp only at htr
  rw [htr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ipEvolvedStep_routedWrap4_lbto
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)} {evictedRedirect : Bool}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redirBefore evictedRedirect) st') :
    st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, hbr⟩ := hs
  rcases hbr with ⟨_, ⟨transient, hst, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨transient, hst, rfl⟩, _, _, rfl⟩
  all_goals exact ⟨Whole.step_loopback hst, Whole.step_timeout4 hst⟩

theorem ipEvolvedStep_routedWrap6_lbto
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (hs : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
  obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, hst, rfl⟩, rfl⟩ := hs
  exact ⟨Whole.step_loopback hst, Whole.step_timeout4 hst⟩

theorem ipEvolvedStep_routedWrap4_gateway4
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)} {evictedRedirect : Bool}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redirBefore evictedRedirect) st') :
    st'.q.gateway4 = st.q.gateway4 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, hbr⟩ := hs
  rcases hbr with ⟨_, ⟨transient, hst, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨transient, hst, rfl⟩, _, _, rfl⟩
  all_goals (have kept := Whole.step_gateway4 hst; exact kept)

theorem ipEvolvedStep_routedWrap6_gateway4
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (hs : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.q.gateway4 = st.q.gateway4 := by
  obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, hst, rfl⟩, rfl⟩ := hs
  have kept := Whole.step_gateway4 hst
  exact kept

theorem ipEvolvedStep_specInv {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpEvolvedStep c₀ st e st') :
    IpLayerRuns.SpecInv st'.q := by
  cases e with
  | normal ev => obtain ⟨_, q', hst, rfl⟩ := hs; exact IpLayerRuns.specInv_hostStep hinv hst
  | routed ev _ sg4 sg6 => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact IpLayerRuns.specInv_step hinv hst
  | taken ev _ _ _ _ => obtain ⟨_, _, _, _, _, _, q', hst, rfl⟩ := hs; exact takenStep_specInv hinv hst
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hre, hhe, _⟩ := ipEvolvedStep_routedWrap4_frame_fields hs
    exact IpLayerRuns.specInv_frame hinv hre hhe
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, hre, hhe, _⟩ := ipEvolvedStep_routedWrap6_frame_fields hs
    exact IpLayerRuns.specInv_frame hinv hre hhe
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | setting _ => exact IpLayerRuns.specInv_frame hinv (IpSettingStep.kept hs).reasm (IpSettingStep.kept hs).heldKey
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | configuredExpire4 _ k _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact IpLayerRuns.specInv_frame hinv rfl rfl

theorem ipEvolvedRuns_specInv {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.1
  | snoc _ hs ih => exact ipEvolvedStep_specInv ih hs

/-- `any_ip` after an event. -/
def _root_.IpLayerTop.IpEvolvedEv.anyIpAfter (old : Bool) : IpEvolvedEv → Bool
  | .setting (.anyIp on _) => on
  | _ => old

/-- The IPv4 groups joined after an event. -/
def _root_.IpLayerTop.IpEvolvedEv.groups4After (old : List U32) : IpEvolvedEv → List U32
  | .setting (.group change) => change.groups4
  | _ => old

/-- The IPv6 groups joined after an event. -/
def _root_.IpLayerTop.IpEvolvedEv.groups6After (old : List U128) : IpEvolvedEv → List U128
  | .setting (.group change) => change.groups6
  | _ => old

/-- The IPv4 reassembly timeout after an event: the one a timeout call sets when IP takes it. -/
def _root_.IpLayerTop.IpEvolvedEv.timeout4After (old : U64) : IpEvolvedEv → U64
  | .setting (.timeout ms ok) => if ok then ms else old
  | _ => old

/-- An event with a time of its own is no setting call, and leaves every setting as it was. -/
theorem ipEvolvedTime_not_setting {e : IpEvolvedEv} {t : Nat} (timed : ipEvolvedTime c₀ e = some t)
    (ev : IpSettingEv) : e ≠ .setting ev := fun same => by subst same; cases timed

/-- What each event writes to the settings. -/
theorem ipEvolvedStep_settings {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpEvolvedStep c₀ st e st') :
    st'.anyIp = e.anyIpAfter st.anyIp ∧ st'.groups4 = e.groups4After st.groups4 ∧
      st'.groups6 = e.groups6After st.groups6 ∧
      st'.timeout4 = e.timeout4After st.timeout4 := by
  cases e with
  | normal _ => obtain ⟨_, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | routed _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | taken _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
    | group => obtain ⟨_, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
    | timeout ms ok => obtain ⟨_, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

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
    obtain ⟨_, a, b, c, d⟩ := hi.1
    exact ⟨a, b, c, d⟩
  | snoc _ hs ih =>
    obtain ⟨a, b, c, d⟩ := ipEvolvedStep_settings hs
    obtain ⟨a', b', c', d'⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [a, a'], by rw [b, b'], by rw [c, c'], by rw [d, d']⟩

/-- The host configuration of a state reads its routers, addresses, groups, IPv6 table,
loopback setting and IPv4 reassembly timeout, not its `any_ip` or model timeout. -/
private theorem ipEvolved_hostConfig_congr {s1 s2 : IpEvolvedState}
    (hg4 : s1.groups4 = s2.groups4) (hg6 : s1.groups6 = s2.groups6)
    (hgw : s1.gateway4 = s2.gateway4) (he4 : s1.addrs4 = s2.addrs4) (hsi : s1.q.six = s2.q.six)
    (hlb : s1.q.loopback = s2.q.loopback) (hto4 : s1.q.timeout4 = s2.q.timeout4)
    (hqg : s1.q.gateway4 = s2.q.gateway4) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
    hg4, hg6, hgw, he4, hsi, hlb, hto4, hqg]

/-- What a `Whole.Step` leaves of the loopback setting and the IPv4 reassembly timeout is
determined by what was there before. -/
private theorem ipEvolved_step_lbto_det {cfg1 cfg2 : HostConfig} {q1 q2 q1' q2' : Whole.State}
    {ev : Whole.Ev} (hlb : q1.loopback = q2.loopback) (hto4 : q1.timeout4 = q2.timeout4)
    (h1 : Whole.Step cfg1 ipChoices q1 ev q1') (h2 : Whole.Step cfg2 ipChoices q2 ev q2') :
    q1'.loopback = q2'.loopback ∧ q1'.timeout4 = q2'.timeout4 := by
  rw [Whole.step_loopback h1, Whole.step_loopback h2, Whole.step_timeout4 h1, Whole.step_timeout4 h2,
    hlb, hto4]
  exact ⟨rfl, rfl⟩

/-- A `TakenStep` sets the loopback setting and the IPv4 reassembly timeout as `Whole.Step`
does. -/
theorem ipEvolved_takenStep_lbto {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hs : TakenStep wide cfg ipChoices q ev q') :
    q'.loopback = ev.loopbackAfter q.loopback ∧ q'.timeout4 = ev.timeout4After q.timeout4 := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact ⟨rfl, rfl⟩
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> exact ⟨rfl, rfl⟩
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> exact ⟨rfl, rfl⟩
  | _ =>
    have step := takenStep_plain rfl hs
    exact ⟨Whole.step_loopback step, Whole.step_timeout4 step⟩

/-- A `TakenStep` keeps the IPv4 default gateway of the RFC state. -/
theorem ipEvolved_takenStep_gateway4 {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hs : TakenStep wide cfg ipChoices q ev q') : q'.gateway4 = q.gateway4 := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> rfl
  | _ => exact Whole.step_gateway4 (takenStep_plain rfl hs)

/-- `HostStep` reads of the hosts only the configuration each holding gives (`hostAt`). -/
private theorem ipEvolved_hostStep_of_hostAt {H H' : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (same : H.hostAt = H'.hostAt) (hs : Whole.HostStep H ipChoices q ev q') :
    Whole.HostStep H' ipChoices q ev q' := by
  obtain ⟨f, a, b, c⟩ := H
  obtain ⟨f', a', b', c'⟩ := H'
  dsimp only at same
  subst same
  cases ev <;> exact hs

theorem ipEvolvedStep_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpEvolvedEv}
    (hpw : s1.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hlb : s1.q.loopback = s2.q.loopback) (hto4 : s1.q.timeout4 = s2.q.timeout4)
    (hqg : s1.q.gateway4 = s2.q.gateway4)
    (hg4 : s1.groups4 = s2.groups4) (hg6 : s1.groups6 = s2.groups6)
    (hgw : s1.gateway4 = s2.gateway4) (he4 : s1.addrs4 = s2.addrs4)
    (hr4 : s1.routes4 = s2.routes4) (hr6 : s1.routes6 = s2.routes6)
    (hre : s1.q.reasm = s2.q.reasm) (hhe : s1.q.held = s2.q.held) (hsi : s1.q.six = s2.q.six)
    (h1 : IpEvolvedStep c₀ s1 e s1') (h2 : IpEvolvedStep c₀ s2 e s2') :
    s1'.gateway4 = s2'.gateway4 ∧ s1'.addrs4 = s2'.addrs4 ∧
    s1'.routes4 = s2'.routes4 ∧ s1'.routes6 = s2'.routes6 ∧
    s1'.q.reasm = s2'.q.reasm ∧ s1'.q.held = s2'.q.held ∧ s1'.q.six = s2'.q.six ∧
    s1'.q.loopback = s2'.q.loopback ∧ s1'.q.timeout4 = s2'.q.timeout4 ∧
    s1'.q.gateway4 = s2'.q.gateway4 := by
  have hCfg : s1.hostConfig c₀ = s2.hostConfig c₀ :=
    ipEvolved_hostConfig_congr hg4 hg6 hgw he4 hsi hlb hto4 hqg
  cases e with
  | normal ev =>
    obtain ⟨_, q1', hs1, rfl⟩ := h1; obtain ⟨_, q2', hs2, rfl⟩ := h2
    have hH : (s1.hosts c₀).hostAt = (s2.hosts c₀).hostAt := by
      simp only [IpEvolvedState.hosts, hostsOfConfig, hg4, hg6, hgw, he4]
    obtain ⟨a, b, c, d, e⟩ :=
      IpLayerRuns.hostStep_det hpw hre hhe hsi hlb hto4 hqg (ipEvolved_hostStep_of_hostAt hH hs1) hs2
    exact ⟨hgw, he4, hr4, hr6, a, b, c, d, e,
      by rw [(ipEvolved_hostStep_of_hostAt hH hs1).gateway4, hs2.gateway4, hqg]⟩
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, q1', hs1, rfl⟩ := h1; obtain ⟨_, _, _, _, _, q2', hs2, rfl⟩ := h2
    rw [hCfg] at hs1
    obtain ⟨a, b⟩ := IpLayerRuns.step_det hpw hre hhe hs1 hs2
    obtain ⟨d, e⟩ := ipEvolved_step_lbto_det hlb hto4 hs1 hs2
    exact ⟨hgw, he4, hr4, hr6, a, b, by rw [Whole.step_six hs1, Whole.step_six hs2, hsi], d, e,
      by rw [Whole.step_gateway4 hs1, Whole.step_gateway4 hs2, hqg]⟩
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, q1', hs1, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, q2', hs2, rfl⟩ := h2
    obtain ⟨a, b⟩ := takenStep_det (by rw [hCfg]) hpw hre hhe hs1 hs2
    obtain ⟨d1, e1⟩ := ipEvolved_takenStep_lbto hs1
    obtain ⟨d2, e2⟩ := ipEvolved_takenStep_lbto hs2
    exact ⟨hgw, he4, hr4, hr6, a, b, by rw [takenStep_six hs1, takenStep_six hs2, hsi],
      by rw [d1, d2, hlb], by rw [e1, e2, hto4],
      by rw [ipEvolved_takenStep_gateway4 hs1, ipEvolved_takenStep_gateway4 hs2, hqg]⟩
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := ipEvolvedStep_routedWrap4_frame_fields h1
    obtain ⟨a2, b2, c2, d2, e2, f2, g2⟩ := ipEvolvedStep_routedWrap4_frame_fields h2
    obtain ⟨l1, t1⟩ := ipEvolvedStep_routedWrap4_lbto h1
    obtain ⟨l2, t2⟩ := ipEvolvedStep_routedWrap4_lbto h2
    exact ⟨by rw [a1, a2, hgw], by rw [b1, b2, he4], by rw [c1, c2, hr4], by rw [d1, d2, hr6],
      by rw [e1, e2, hre], by rw [f1, f2, hhe], by rw [g1, g2, hsi], by rw [l1, l2, hlb],
      by rw [t1, t2, hto4],
      by rw [ipEvolvedStep_routedWrap4_gateway4 h1, ipEvolvedStep_routedWrap4_gateway4 h2, hqg]⟩
  | routedWrap6 _ _ _ _ =>
    obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := ipEvolvedStep_routedWrap6_frame_fields h1
    obtain ⟨a2, b2, c2, d2, e2, f2, g2⟩ := ipEvolvedStep_routedWrap6_frame_fields h2
    obtain ⟨l1, t1⟩ := ipEvolvedStep_routedWrap6_lbto h1
    obtain ⟨l2, t2⟩ := ipEvolvedStep_routedWrap6_lbto h2
    exact ⟨by rw [a1, a2, hgw], by rw [b1, b2, he4], by rw [c1, c2, hr4], by rw [d1, d2, hr6],
      by rw [e1, e2, hre], by rw [f1, f2, hhe], by rw [g1, g2, hsi], by rw [l1, l2, hlb],
      by rw [t1, t2, hto4],
      by rw [ipEvolvedStep_routedWrap6_gateway4 h1, ipEvolvedStep_routedWrap6_gateway4 h2, hqg]⟩
  | commit _ =>
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; exact ⟨rfl, rfl, rfl, rfl, hre, hhe, rfl, hlb, hto4, rfl⟩
  | setting ev =>
    have a := IpSettingStep.kept h1
    have b := IpSettingStep.kept h2
    refine ⟨by rw [a.gateway4, b.gateway4, hgw], by rw [a.addrs4, b.addrs4, he4],
      by rw [a.routes4, b.routes4, hr4], by rw [a.routes6, b.routes6, hr6],
      by rw [a.reasm, b.reasm, hre], by rw [a.heldKey, b.heldKey, hhe], by rw [a.six, b.six, hsi],
      by rw [a.loopback, b.loopback, hlb], ?_, ?_⟩
    all_goals cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2; first | exact hto4 | exact hqg
    | group => obtain ⟨_, _, _, rfl⟩ := h1; obtain ⟨_, _, _, rfl⟩ := h2; first | exact hto4 | exact hqg
    | timeout ms ok =>
      obtain ⟨q1', hs1, rfl⟩ := h1; obtain ⟨q2', hs2, rfl⟩ := h2
      first
        | exact (ipEvolved_step_lbto_det hlb hto4 ((Whole.hostStep_iff (by intro h; cases h)).1 hs1)
            ((Whole.hostStep_iff (by intro h; cases h)).1 hs2)).2
        | rw [hs1.gateway4, hs2.gateway4, hqg]
  | configuredOut _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | configuredOutUnsent _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi, hlb, hto4, hqg⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc1⟩ := h1; obtain ⟨_, _, hc2⟩ := h2
    rcases hc1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hc2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨hgw, he4, hr4, hr6, hre, hhe, rfl, hlb, hto4, hqg⟩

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
      hi1.2.2.1.trans hi2.2.2.1.symm, hi1.2.2.2.1.trans hi2.2.2.2.1.symm,
      hi1.2.2.2.2.1.fields.reasm_nil.trans hi2.2.2.2.2.1.fields.reasm_nil.symm,
      hi1.2.2.2.2.1.fields.held_none.trans hi2.2.2.2.2.1.fields.held_none.symm,
      hi1.2.2.2.2.2.1.1.trans hi2.2.2.2.2.2.1.1.symm,
      hi1.2.2.2.2.2.1.2.2.1.trans hi2.2.2.2.2.2.1.2.2.1.symm,
      hi1.2.2.2.2.2.1.2.2.2.trans hi2.2.2.2.2.2.1.2.2.2.symm,
      hi1.2.2.2.2.2.1.2.1.trans hi2.2.2.2.2.2.1.2.1.symm⟩
  | snoc hprev1 hs1 ih =>
    obtain ⟨s0, hprev2, hs2⟩ := ipEvolvedRuns_snoc_inv h2
    obtain ⟨a, b, c, d, e, f, g, lb, tm, qg⟩ := ih hprev2
    obtain ⟨_, p4, p6, _⟩ := ipEvolvedRuns_settings hprev1
    obtain ⟨_, r4, r6, _⟩ := ipEvolvedRuns_settings hprev2
    exact ipEvolvedStep_det (ipEvolvedRuns_specInv hprev1).1 lb tm qg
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

theorem ipEvolved_overdue_congr {s1 s2 : IpEvolvedState} {t : Nat}
    (hre : s1.q.reasm = s2.q.reasm) :
    s1.q.Overdue t → s2.q.Overdue t := by
  intro ⟨k, r, hm, hu, hl⟩
  exact ⟨k, r, hre ▸ hm, hu, hl⟩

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
    obtain ⟨_, q', hst, rfl⟩ := hs
    by_cases hr : ev.Reconfig
    · exact ipEvolved_overdue_congr (s1 := { st with q := q' }) (s2 := st) (hst.reconfig_frame hr).1 hov
    · exact IpLayerRuns.overdue_mono ((Whole.hostStep_iff hr).1 hst) ht hov
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs
    exact IpLayerRuns.overdue_mono hst ht hov
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, q', hst, rfl⟩ := hs
    exact takenStep_overdue hst ht hov
  | routedWrap4 _ _ _ _ _ _ =>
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
    obtain ⟨_, _, hc⟩ := hs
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
    obtain ⟨_, q', hst, rfl⟩ := hs
    by_cases hr : ev.Reconfig
    · rw [(hst.reconfig_frame hr).1]; exact hmem
    · exact IpLayerRuns.step_keeps_entry hinv ((Whole.hostStep_iff hr).1 hst)
        hmem hun hsound hlate hfrom hnot
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs
    exact IpLayerRuns.step_keeps_entry hinv hst hmem hun hsound hlate hfrom hnot
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, q', hst, rfl⟩ := hs
    exact takenStep_keeps_entry hinv hst hmem hun hsound hlate hfrom hnot
  | routedWrap4 _ _ _ _ _ _ =>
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
    obtain ⟨_, _, hc⟩ := hs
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
            ⟨(fun no => no), _, (Whole.hostStep_iff (by intro h; cases h)).2 hStep6, rfl⟩,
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
          ⟨id, _, (Whole.hostStep_iff (by intro h; cases h)).2 ⟨rest, hcons, hBig.1, hBig.2, rfl⟩, rfl⟩,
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

/-- Lift any `Whole.HostStep` run over `H` (`HostsOf H c₀ e4₀ g4 g6`) to an evolved
run over `l.map .normal`. -/
theorem ipEvolved_runs_of_normal {H : Whole.Hosts} {ctor : Whole.State → Prop}
    (hH : HostsOf H c₀ e4₀ g4 g6) (hlb : H.loopback₀ = c₀.loopback)
    (hto : H.timeout4₀ = c₀.reassembly_timeout_ms.val)
    (hgw₀ : H.gateway4₀ = RfcFormIpReading.ipGateway4 c₀.gateway4) {l : List Whole.Ev} {q : Whole.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ctor q₀)
      (Whole.HostStep H ipChoices) l q)
    (quiet : ∀ e ∈ l, ¬ e.SetsHost) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 H.six₀ ctor) (IpEvolvedStep c₀)
      (l.map .normal) ⟨c₀.any_ip, g4, g6, c₀.reassembly_timeout_ms, c₀.gateway4, e4₀, [], [], q⟩ := by
  induction hrun with
  | nil hi => exact .nil ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hi.1.1,
      ⟨hi.1.2.1, hi.1.2.2.1.trans hgw₀, hi.1.2.2.2.1.trans hlb, hi.1.2.2.2.2.trans hto⟩, hi.2⟩
  | @snoc l0 q0 q1 e _ hstep ih =>
    rw [List.map_append, List.map_singleton]
    refine .snoc (ih fun x hx => quiet x (List.mem_append_left _ hx))
      ⟨quiet e (List.mem_append_right _ (List.mem_singleton_self _)), q1, ?_, rfl⟩
    have hSame : ∀ v, H.now v = (hostsOfConfig c₀ c₀.gateway4 e4₀ g4 g6 q0.six).now v :=
      fun v => hostsOf_eq_hostsOfConfig hH v
    by_cases hr : e.Reconfig
    · cases e with
      | linkMtu lm =>
        rcases hstep with ⟨heq, hq1⟩ | ⟨hne, owed', hrev, hq1⟩
        · exact Or.inl ⟨heq, by simpa [IpEvolvedState.hosts, ← hSame] using hq1⟩
        · exact Or.inr ⟨hne, owed', by simpa [IpEvolvedState.hosts, ← hSame] using hrev,
            by simpa [IpEvolvedState.hosts, ← hSame] using hq1⟩
      | linkAddress r =>
        rcases hstep with ⟨heq, hq1⟩ | ⟨hne, owed', hrev, hq1⟩
        · exact Or.inl ⟨heq, hq1⟩
        · exact Or.inr ⟨hne, owed', by simpa [IpEvolvedState.hosts, ← hSame] using hrev, hq1⟩
      | setGateway4 _ _ =>
        exact ((quiet _ (List.mem_append_right _ (List.mem_singleton_self _))) trivial).elim
      | _ => cases hr
    · exact (Whole.hostStep_iff hr).2 (by
        change Whole.Step ((hostsOfConfig c₀ c₀.gateway4 e4₀ g4 g6 q0.six).now q0) ipChoices q0 e q1
        rw [← hSame]; exact (Whole.hostStep_iff hr).1 hstep)

theorem ipEvolved_latest_map_normal (H : Whole.Hosts) (l : List Whole.Ev) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l.map .normal) =
      (Whole.whole H ipChoices).latest l := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, Machines.Rfc.latest, ih]; rfl

private theorem flatMap_map_normal {α : Type} (f : IpEvolvedEv → List α)
    (g : Whole.Ev → List α) (h : ∀ e, f (.normal e) = g e) (l : List Whole.Ev) :
    (l.map .normal).flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [h, ih]

theorem ipEvolved_kept_of_normal {H : Whole.Hosts} {l : List Whole.Ev} {h : List IpEv}
    (hH : HostsOf H c₀ e4₀ g4 g6) (hlb : H.loopback₀ = c₀.loopback)
    (hto : H.timeout4₀ = c₀.reassembly_timeout_ms.val)
    (hgw₀ : H.gateway4₀ = RfcFormIpReading.ipGateway4 c₀.gateway4)
    (hKept : Kept (Whole.whole H ipChoices) RfcFormIpReading.ipReading l h)
    (quiet : ∀ e ∈ l, ¬ e.SetsHost) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 H.six₀) RfcFormIpReading.ipReading (l.map .normal) h where
  allowed := by
    obtain ⟨q, hrun⟩ := hKept.allowed
    exact ⟨⟨c₀.any_ip, g4, g6, c₀.reassembly_timeout_ms, c₀.gateway4, e4₀, [], [], q⟩,
      ipEvolved_runs_of_normal hH hlb hto hgw₀ (runs_start_imp (fun _ hi => ⟨hi, trivial⟩) hrun) quiet⟩
  below := by
    rw [flatMap_map_normal _ (Whole.whole H ipChoices).below (fun _ => rfl)]; exact hKept.below
  above := by
    rw [flatMap_map_normal _ (Whole.whole H ipChoices).above (fun _ => rfl)]; exact hKept.above
  up := by
    change List.Forall₂ _ _ ((l.map .normal).flatMap (ipEvolvedUp c₀))
    rw [flatMap_map_normal _ (Whole.whole H ipChoices).up (fun _ => rfl)]; exact hKept.up
  down := by
    change List.Forall₂ _ _ ((l.map .normal).flatMap (ipEvolvedDown c₀))
    rw [flatMap_map_normal _ (Whole.whole H ipChoices).down (fun _ => rfl)]; exact hKept.down

end EvolvedRunTheory

#print axioms ipEvolvedRuns_specInv
#print axioms ipEvolvedRuns_det
#print axioms ipEvolved_overdue_mono
#print axioms ipEvolved_step_keeps_entry
#print axioms ipEvolved_not_overdue_of_recoverable
#print axioms ipEvolved_recoverable_of_not_overdue
#print axioms ipEvolved_onTime_of_runs
#print axioms ipEvolved_finished_of_nil
#print axioms ipEvolved_runs_of_normal
#print axioms ipEvolved_kept_of_normal

end StackGlue.Poll
