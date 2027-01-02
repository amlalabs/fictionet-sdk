import IpLayer.Top.Form.EvolvedStep
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenStep

/-! One step of the evolved IP rule: it keeps the invariant of the open reassemblies, writes
the settings its event names, and is decided by the event and the state before it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config}

theorem ipEvolvedStep_routedWrap4_frame_fields
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redir : Option (U32 × U32 × U8 × U32)}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redir) st') :
    st'.gateway4 = st.gateway4 ∧ st'.addrs4 = st.addrs4 ∧
    st'.routes4 = st.routes4 ∧ st'.routes6 = st.routes6 ∧
    st'.q.reasm = st.q.reasm ∧ st'.q.held = st.q.held ∧ st'.q.six = st.q.six := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨transient, hst, rfl⟩, rfl⟩, rfl⟩ := hs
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
    {redir : Option (U32 × U32 × U8 × U32)}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redir) st') :
    st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨transient, hst, rfl⟩, rfl⟩, rfl⟩ := hs
  exact ⟨Whole.step_loopback hst, Whole.step_timeout4 hst⟩

theorem ipEvolvedStep_routedWrap6_lbto
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (hs : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.q.loopback = st.q.loopback ∧ st'.q.timeout4 = st.q.timeout4 := by
  obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, hst, rfl⟩, rfl⟩ := hs
  exact ⟨Whole.step_loopback hst, Whole.step_timeout4 hst⟩

theorem ipEvolvedStep_routedWrap4_gateway4
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redir : Option (U32 × U32 × U8 × U32)}
    (hs : IpEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redir) st') :
    st'.q.gateway4 = st.q.gateway4 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨transient, hst, rfl⟩, rfl⟩, rfl⟩ := hs
  have kept := Whole.step_gateway4 hst
  exact kept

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
  | normal ev =>
    obtain ⟨⟨_, _, ⟨_, hst, rfl⟩, rfl⟩, -⟩ := hs
    have kept := IpLayerRuns.specInv_hostStep (q := { st.q with sent4 := [] }) hinv hst
    exact kept
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs
    have kept := IpLayerRuns.specInv_step (q := { st.q with sent4 := [] }) hinv hst
    exact kept
  | taken ev _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs
    have kept := takenStep_specInv (q := { st.q with sent4 := [] }) hinv hst
    exact kept
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hre, hhe, _⟩ := ipEvolvedStep_routedWrap4_frame_fields hs
    exact IpLayerRuns.specInv_frame hinv hre hhe
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, hre, hhe, _⟩ := ipEvolvedStep_routedWrap6_frame_fields hs
    exact IpLayerRuns.specInv_frame hinv hre hhe
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | setting _ => exact IpLayerRuns.specInv_frame hinv (IpSettingStep.kept hs).reasm (IpSettingStep.kept hs).heldKey
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; exact IpLayerRuns.specInv_frame hinv rfl rfl
  | configuredExpire4 _ k _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact IpLayerRuns.specInv_remove hinv k rfl rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact IpLayerRuns.specInv_frame hinv rfl rfl

/-- `any_ip` after an event. -/
def IpEvolvedEv.anyIpAfter (old : Bool) : IpEvolvedEv → Bool
  | .setting (.anyIp on _) => on
  | _ => old

/-- The IPv4 groups joined after an event. -/
def IpEvolvedEv.groups4After (old : List U32) : IpEvolvedEv → List U32
  | .setting (.group change) => change.groups4
  | _ => old

/-- The IPv6 groups joined after an event. -/
def IpEvolvedEv.groups6After (old : List U128) : IpEvolvedEv → List U128
  | .setting (.group change) => change.groups6
  | _ => old

/-- The IPv4 reassembly timeout after an event: the one a timeout call sets when IP takes it. -/
def IpEvolvedEv.timeout4After (old : U64) : IpEvolvedEv → U64
  | .setting (.timeout ms ok) => if ok then ms else old
  | _ => old

/-- What each event writes to the settings. -/
theorem ipEvolvedStep_settings {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpEvolvedStep c₀ st e st') :
    st'.anyIp = e.anyIpAfter st.anyIp ∧ st'.groups4 = e.groups4After st.groups4 ∧
      st'.groups6 = e.groups6After st.groups6 ∧
      st'.timeout4 = e.timeout4After st.timeout4 := by
  cases e with
  | normal _ => obtain ⟨⟨_, _, _, rfl⟩, -⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | routed _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | taken _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
    | group => obtain ⟨_, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
    | timeout ms ok => obtain ⟨_, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ⟨rfl, rfl, rfl, rfl⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The host configuration of a state reads its routers, addresses, groups, IPv6 table,
loopback setting and IPv4 reassembly timeout, not its `any_ip` or model timeout. -/
theorem ipEvolved_hostConfig_congr {s1 s2 : IpEvolvedState}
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
  | refused => rw [Whole.Loses.frame hs]; exact ⟨rfl, rfl⟩
  | _ =>
    have step := takenStep_plain rfl hs
    exact ⟨Whole.step_loopback step, Whole.step_timeout4 step⟩

/-- A step for an address only taken in is one of the wider host, unless it sends an ICMPv6 error. -/
theorem AnyIds4.plain {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (plain : hasTakenRule ev = false)
    (step : AnyIds4 (TakenStep wide cfg ipChoices) q ev q') : AnyIds4 (Whole.Step wide ipChoices) q ev q' := by
  obtain ⟨q₁, one, same⟩ := step
  exact ⟨q₁, takenStep_plain plain one, same⟩

/-- A step that reads none of the IPv4 datagrams sent is a step of the rules. -/
theorem AnyIds4.silentStep {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : AnyIds4 (Whole.Step cfg ipChoices) q ev q') (ordinary : ¬ ev.Reconfig)
    (silent : ev.readsIds4 = false) : Whole.Step cfg ipChoices q ev q' :=
  (anyIds4_iff.1 step).step ordinary silent

/-- The same for a step of the host. -/
theorem AnyIds4.silentHost {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : AnyIds4 (Whole.HostStep H ipChoices) q ev q') (silent : ev.readsIds4 = false) :
    Whole.HostStep H ipChoices q ev q' :=
  (Whole.hostStep_iff_anyIds4 ..).2 ⟨step, fun reads => by rw [silent] at reads; cases reads⟩

/-- A `TakenStep` keeps the IPv4 default gateway of the RFC state. -/
theorem ipEvolved_takenStep_gateway4 {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hs : TakenStep wide cfg ipChoices q ev q') : q'.gateway4 = q.gateway4 := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> rfl
  | refused => rw [Whole.Loses.frame hs]
  | _ => exact Whole.step_gateway4 (takenStep_plain rfl hs)

/-- Steps of the same event from states with the same reassemblies and settings lead to such states. -/
theorem ipEvolved_takenStep_det {wide wide' cfg cfg' : HostConfig} {q1 q2 q1' q2' : Whole.State} {ev : Whole.Ev}
    (same : IpLayerRuns.TouchesReasm ev → wide = wide') (apart : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1))
        (reasm : q1.reasm = q2.reasm)
    (held : q1.held = q2.held) (slots : q1.slots = q2.slots) (six : q1.six = q2.six) (loopback : q1.loopback = q2.loopback)
    (timeout : q1.timeout4 = q2.timeout4) (gateway : q1.gateway4 = q2.gateway4)
    (one : TakenStep wide cfg ipChoices q1 ev q1') (two : TakenStep wide' cfg' ipChoices q2 ev q2') :
    q1'.reasm = q2'.reasm ∧ q1'.held = q2'.held ∧ q1'.six = q2'.six ∧ q1'.loopback = q2'.loopback ∧
      q1'.timeout4 = q2'.timeout4 ∧ q1'.gateway4 = q2'.gateway4 := by
  obtain ⟨reasm, held⟩ := takenStep_det same apart reasm held slots one two
  have ⟨loopback1, timeout1⟩ := ipEvolved_takenStep_lbto one
  have ⟨loopback2, timeout2⟩ := ipEvolved_takenStep_lbto two
  exact ⟨reasm, held, by rw [takenStep_six one, takenStep_six two, six], by rw [loopback1, loopback2, loopback],
    by rw [timeout1, timeout2, timeout], by rw [ipEvolved_takenStep_gateway4 one, ipEvolved_takenStep_gateway4 two, gateway]⟩

/-- `HostStep` reads of the hosts only the configuration each holding gives (`hostAt`). -/
private theorem ipEvolved_hostStep_of_hostAt {H H' : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (same : H.hostAt = H'.hostAt) (hs : Whole.HostStep H ipChoices q ev q') (grows : H.grows₀ = H'.grows₀ := by rfl) :
    Whole.HostStep H' ipChoices q ev q' := by
  cases H; cases H'
  dsimp only at same grows
  subst same grows
  cases ev <;> exact hs

/-- Every evolved step preserves the reassembly slot count `q.slots`. -/
theorem ipEvolvedStep_slots {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpEvolvedStep c₀ st e st') : st'.q.slots = st.q.slots := by
  cases e with
  | normal ev =>
    obtain ⟨⟨_, _, ⟨_, hst, rfl⟩, rfl⟩, -⟩ := hs
    by_cases hre : ev.Reconfig
    · exact (hst.reconfig_frame hre).2.2.2.1
    · simpa using takenStep_slots (hst.taken hre)
  | routed ev _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs
    simpa using step_slots hst
  | taken ev _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs
    simpa using takenStep_slots hst
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨_, hst, rfl⟩, rfl⟩, rfl⟩ := hs
    simpa using step_slots hst
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, hst, rfl⟩, rfl⟩ := hs
    simpa using step_slots hst
  | commit _ => obtain ⟨_, rfl⟩ := hs; rfl
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := hs; rfl
    | group => obtain ⟨_, rfl⟩ := hs; rfl
    | timeout => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp hs; split <;> rfl
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; rfl
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; rfl
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; rfl
  | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem ipEvolvedStep_det {s1 s2 s1' s2' : IpEvolvedState} {e : IpEvolvedEv}
    (hpw : s1.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (hlb : s1.q.loopback = s2.q.loopback) (hto4 : s1.q.timeout4 = s2.q.timeout4)
    (hqg : s1.q.gateway4 = s2.q.gateway4) (hslots : s1.q.slots = s2.q.slots)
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
    obtain ⟨⟨_, _, ⟨q1', hs1, rfl⟩, rfl⟩, -⟩ := h1; obtain ⟨⟨_, _, ⟨q2', hs2, rfl⟩, rfl⟩, -⟩ := h2
    have hH : (s1.hosts c₀).hostAt = (s2.hosts c₀).hostAt := by
      simp only [IpEvolvedState.hosts, hostsOfConfig, hg4, hg6, hgw, he4]
    obtain ⟨a, b, c, d, e⟩ :=
      IpLayerRuns.hostStep_det (by exact hpw) (by exact hre) (by exact hhe) (by exact hsi) (by exact hlb)
        (by exact hto4) (by exact hqg) (by exact hslots) (ipEvolved_hostStep_of_hostAt hH hs1) hs2
    exact ⟨hgw, he4, hr4, hr6, a, b, c, d, e,
      by
        change q1'.gateway4 = q2'.gateway4
        rw [(ipEvolved_hostStep_of_hostAt hH hs1).gateway4, hs2.gateway4]
        exact congrArg _ hqg⟩
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, ⟨q1', hs1, rfl⟩, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, ⟨q2', hs2, rfl⟩, rfl⟩ := h2
    rw [hCfg] at hs1
    obtain ⟨a, b⟩ := IpLayerRuns.step_det (fun _ => rfl) (by exact hpw) (by exact hre) (by exact hhe) (by exact hslots) hs1 hs2
    obtain ⟨d, e⟩ := ipEvolved_step_lbto_det (by exact hlb) (by exact hto4) hs1 hs2
    exact ⟨hgw, he4, hr4, hr6, a, b, (Whole.step_six hs1).trans (hsi.trans (Whole.step_six hs2).symm), d, e,
      (Whole.step_gateway4 hs1).trans (hqg.trans (Whole.step_gateway4 hs2).symm)⟩
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, _, ⟨q1', hs1, rfl⟩, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, _, ⟨q2', hs2, rfl⟩, rfl⟩ := h2
    have det := ipEvolved_takenStep_det
      (fun _ => congrArg (fun cfg => hostConfigTaking (hostConfigWithStatic cfg sg4 sg6) address) hCfg) (by exact hpw)
          (by exact hre)
      (by exact hhe) (by exact hslots) (by exact hsi) (by exact hlb) (by exact hto4) (by exact hqg) hs1 hs2
    exact ⟨hgw, he4, hr4, hr6, det⟩
  | routedWrap4 _ _ _ _ _ =>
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
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | configuredOutUnsent _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | groupOut _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := h1; obtain ⟨_, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | groupOutUnsent _ _ _ =>
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, hre, hhe, hsi, hlb, hto4, hqg⟩
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, rfl⟩ := h2
    exact ⟨hgw, he4, hr4, hr6, by simp [hre], by simp [hhe], hsi, hlb, hto4, hqg⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc1⟩ := h1; obtain ⟨_, _, _, _, hc2⟩ := h2
    rcases hc1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hc2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨hgw, he4, hr4, hr6, hre, hhe, rfl, hlb, hto4, hqg⟩

theorem ipEvolved_overdue_congr {s1 s2 : IpEvolvedState} {t : Nat}
    (hre : s1.q.reasm = s2.q.reasm) :
    s1.q.Overdue t → s2.q.Overdue t := by
  intro ⟨k, r, hm, hu, hl⟩
  exact ⟨k, r, hre ▸ hm, hu, hl⟩

#print axioms ipEvolvedStep_specInv
#print axioms ipEvolvedStep_settings
#print axioms ipEvolvedStep_det

end IpLayerTop
