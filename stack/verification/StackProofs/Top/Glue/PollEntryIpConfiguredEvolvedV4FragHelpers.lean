import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Reasm
import StackProofs.Top.Glue.PollEntryIpConfiguredFragHelpersV4
import IpLayer.Lemmas.SpecFields.FragEvent4

/-! Evolved IPv4 fragment reassembly helpers on `IpEvolvedInv` with live static
routes `r4`/`r6`, retained legacy IPv4 reassemblies, and retained legacy IPv4
owed frames:
- `ipEvolvedInv_with_reasm_update`: replaces `s.reasm` and `q.reasm` in `IpEvolvedInv`,
- `reasm_free_drop_evolved`: frees an active IPv4 gathering slot on `IpEvolvedInv`,
- `v4_frag_finish_evolved`: runs `Reassembly.complete` and `v4_reassembled_evolved`,
- `v4_frag_past_last_evolved`: handles `Reassembly.ends = ok (false, _)`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4FragHelpers

variable {R MB : Usize}

/-- Replace `s.reasm` with `r_cur` and `q.reasm` with `rest ++ [(k, r_new)]` in `IpEvolvedInv`. -/
theorem ipEvolvedInv_with_reasm_update
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {reasmCfg : HostConfig}
    (hto : ∀ k0, timeout reasmCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    {r_cur : IpReasmF4 R MB} {rest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {k : FictionetSpec.Ip.Host.Key} {r_new : FictionetSpec.Ip.Host.Reassembly}
    (hrest_sub : ∀ e ∈ rest, e ∈ q.reasm)
    (hr_cur : ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg r_cur (rest ++ [(k, r_new)]))
    (hcnt : r_cur.count = s.reasm.count) (hdm : r_cur.data_max = s.reasm.data_max)
    (hhold : r_cur.holding = r_cur.count)
    (hsound_new : IpLayerRuns.Sound r_new) (hnab_new : r_new.abandoned = false) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r_cur } { q with reasm := rest ++ [(k, r_new)] } where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl
  addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take
  groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := hinv.last4; last4Redir := hinv.last4Redir; redirGateway := hinv.redirGateway
  routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
  reasm := ⟨reasmCfg, hto, hr_cur⟩
  owed := hinv.owed; icmpCountHalf := hinv.icmpCountHalf
  icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax
  owedWire := hinv.owedWire
  limit := hinv.limit; limit4 := hinv.limit4; limitLeNow := hinv.limitLeNow; nowBelowMax := hinv.nowBelowMax
  paths := hinv.paths; ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock
  ident4Deadline := hinv.ident4Deadline; sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone
  anyIpOff := hinv.anyIpOff
  routes4Len := hinv.routes4Len; routes4Take := hinv.routes4Take
  routes6Len := hinv.routes6Len; routes6Take := hinv.routes6Take
  expiry6Min := hinv.expiry6Min; expiry4Min := hinv.expiry4Min; agedLe := hinv.agedLe
  slotsFrozen := by show q.slots = r_cur.count.val; rw [hcnt]; exact hinv.slotsFrozen
  ringFrozen := hinv.ringFrozen
  dataRoom := by show FictionetSpec.Ip.Host.limit4 _ ≤ r_cur.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
  reassemblyData4 := by show q.reassembly_data4 = some r_cur.data_max.val; rw [hdm]; exact hinv.reassemblyData4
  sound := fun k0 r0 hm => by
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hpair
    · exact hinv.sound k0 r0 (hrest_sub _ hm)
    · rw [(Prod.mk.inj hpair).2]; exact hsound_new
  v4Live := fun s0 d0 p0 i0 r0 hm => by
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hpair
    · exact hinv.v4Live s0 d0 p0 i0 r0 (hrest_sub _ hm)
    · rw [(Prod.mk.inj hpair).2]; exact hnab_new
  pmtu := hinv.pmtu; pmtu4 := hinv.pmtu4; acquiring4 := hinv.acquiring4
  sixLen := hinv.sixLen; six := hinv.six; sixValid := hinv.sixValid; holdNone := hhold

/-- Freeing slot `atIdx` from any intermediate `r_x` (whose memory and slots
other than `atIdx` match `r0`) restores `IpEvolvedInv` on `qrRest`. -/
theorem reasm_free_drop_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {cfg : HostConfig} (hto : ∀ k0, timeout cfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (atIdx : Usize) (r0 r_x : IpReasmF4 R MB)
    (qr0 qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (k : FictionetSpec.Ip.Host.Key)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max)
    (hhold0 : r0.holding = s.reasm.holding)
    (hrinv0 : ReasmInv (StackEffect.Tx.ipMem R MB) cfg r0 qr0)
    (hss0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key) (hkey_eq : keyOf key = k)
    (hrest_sub : ∀ e ∈ qrRest, e ∈ q.reasm) (hrest_ne : ∀ e ∈ qrRest, e.1 ≠ k)
    (hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest))
    (hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hwf_x : ReasmWf (StackEffect.Tx.ipMem R MB) r_x)
    (hcnt_x : r_x.count = r0.count) (hdm_x : r_x.data_max = r0.data_max)
    (hhold_x : r_x.holding = r0.holding) (hmem_x : r_x.memory = r0.memory)
    (hother_x : ∀ ssx, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
      ∃ (hl : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
        ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hl; omega)) :
    ∃ r_f, reasm.Reassembly.free (StackEffect.Tx.ipMem R MB) r_x atIdx = ok r_f ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff }, reasm := r_f }
        { q with reasm := qrRest } := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨ss0', bs0', hsl0⟩ := hrinv0.wf.memSlices
  have hs0' := hsl0.slots_ref; rw [hss0, Result.ok.injEq] at hs0'; subst ss0'
  have hb0' := hsl0.memory_ref; rw [hbs0, Result.ok.injEq] at hb0'; subst bs0'
  obtain ⟨_, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
  obtain ⟨ssx, bsx, hslx⟩ := hwf_x.memSlices
  have hbsx_eq : bsx = bs0 := Result.ok_injective (hslx.memory_ref.symm.trans (by rw [hmem_x]; exact hbs0))
  subst bsx
  obtain ⟨hssxl, hssx_ne⟩ := hother_x ssx hslx.slots_ref
  have hhold_ne : r_x.holding.val ≠ atIdx.val := by
    rw [hhold_x]; intro heq
    have hh := (hsl0.held_iff atIdx.val hat_lt0).mpr heq.symm
    rw [hgath0] at hh; cases hh
  obtain ⟨r_f, hfree⟩ := reasm_free_other_spec mem cfg r_x qrRest atIdx hwf_x.laws hwf_x.dataMaxBound
    hwf_x.dataMaxAligned hwf_x.holdingBound (by rw [hcnt_x]; exact hat_lt0) hhold_ne hpw_rest
    ⟨ssx, bs0, hslx.slots_ref, hslx.memory_ref, hslx.count_le, hslx.memory_fit, hslx.slot_wf,
      fun i hi _ => hslx.held_iff i hi, hslx.keys_distinct,
      fun i hi hilen hne hact => by
        rw [hcnt_x] at hi
        have hi0 : i < ss0.val.length := by simp only [Slice.length] at hssxl; omega
        rw [hssx_ne i hilen hne] at hact ⊢
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hi0 hact
        have hkne : keyOf (ss0.val[i]'hi0).key ≠ k := fun heqk =>
          hsl0.keys_distinct i atIdx.val hi hat_lt0 hne hact (by rw [hgath0]; rfl)
            (keyOf_inj hmt0.keyCanon (hact_qr0 atIdx.val hat_lt0 hvl0 (by rw [hgath0]; rfl)).choose_spec.2.keyCanon
              (heqk.trans (by rw [hkey0, hkey_eq])))
        exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by rw [hdm_x]; exact hmt0⟩,
      fun k0 q0 hm0 => by
        have hkne : k0 ≠ k := hrest_ne (k0, q0) hm0
        obtain ⟨i, hi, hi0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
        have hne : i ≠ atIdx.val := fun heq => by subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
        have hix : i < ssx.val.length := by simp only [Slice.length] at hssxl; omega
        exact ⟨i, by rw [hcnt_x]; exact hi, hix, hne, by rw [hssx_ne i hix hne]; exact hact,
          by rw [hdm_x, hssx_ne i hix hne]; exact hmt0⟩⟩
  have hinv_eff := hinv.with_now (now' := eff) heff_ge heff_lt
  refine ⟨r_f, hfree.ok_eq, {
    memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk, pmax := hinv_eff.pmax.frame rfl rfl rfl,
    addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
    groups4Len := hinv_eff.groups4Len, groups4Take := hinv_eff.groups4Take,
    groups6Len := hinv_eff.groups6Len, groups6Take := hinv_eff.groups6Take,
    last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir,
    redirGateway := hinv_eff.redirGateway, routeCache := ⟨hinv_eff.routeCache.last4_empty, hinv_eff.routeCache.last6_valid⟩,
    reasm := ⟨cfg, hto, hfree.inv⟩, owed := hinv_eff.owed,
    icmpCountHalf := hinv_eff.icmpCountHalf, icmpSizeMtu := hinv_eff.icmpSizeMtu,
    icmpSizeMax := hinv_eff.icmpSizeMax, owedWire := hinv_eff.owedWire,
    limit := hinv_eff.limit, limit4 := hinv_eff.limit4, limitLeNow := hinv_eff.limitLeNow,
    nowBelowMax := hinv_eff.nowBelowMax, paths := hinv_eff.paths,
    ident4Valid := hinv_eff.ident4Valid, ident4Clock := hinv_eff.ident4Clock,
    ident4Deadline := hinv_eff.ident4Deadline, sent4Ids := hinv_eff.sent4Ids, heldNone := hinv_eff.heldNone,
    anyIpOff := hinv_eff.anyIpOff, routes4Len := hinv_eff.routes4Len, routes4Take := hinv_eff.routes4Take,
    routes6Len := hinv_eff.routes6Len, routes6Take := hinv_eff.routes6Take,
    expiry6Min := hinv_eff.expiry6Min, expiry4Min := hinv_eff.expiry4Min, agedLe := hinv_eff.agedLe,
    slotsFrozen := by show q.slots = r_f.count.val; rw [hfree.count_eq, hcnt_x, hcnt0]; exact hinv.slotsFrozen,
    ringFrozen := hinv_eff.ringFrozen,
    dataRoom := by show FictionetSpec.Ip.Host.limit4 _ ≤ r_f.data_max.val + 20; rw [hfree.data_max_eq, hdm_x, hdm0]; exact hinv.dataRoom,
    reassemblyData4 := by show q.reassembly_data4 = some r_f.data_max.val; rw [hfree.data_max_eq, hdm_x, hdm0]; exact hinv.reassemblyData4,
    sound := fun k0 r0' hm => hinv.sound k0 r0' (hrest_sub _ hm),
    v4Live := fun s0 d0 p0 i0 r0' hm => hinv.v4Live s0 d0 p0 i0 r0' (hrest_sub _ hm),
    pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
    sixLen := hinv_eff.sixLen, six := hinv_eff.six, sixValid := hinv_eff.sixValid,
    holdNone := by rw [hfree.holding_eq, hhold_x, hhold0, hfree.count_eq, hcnt_x, hcnt0]; exact hinv.holdNone }⟩

/-- Silent post-fragment step (`dropReasm4` or `completeReasmIcmp4`, possibly
with a static-route IPv4 gateway `sg4`). -/
structure V4FragPostStepEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState R MB) (q1 : Whole.State) (t : Nat)
    (ev2 : Whole.Ev) (sg4 : Option U32) (q2 : Whole.State) : Prop where
  not_reconfig : ¬ ev2.Reconfig
  route_ok : ∀ gw, sg4 = some gw →
    ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 t (some gw.bv)
  step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices q1 ev2 q2
  below_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev2 = []
  above_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev2 = []
  up_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev2 = []
  down_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev2 = []
  time_ok : ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = none ∧ sg4 = none) ∨
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = some t
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q2
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q1.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q2.paths
  sent4_eq : q2.sent4 = q1.sent4
  errors6_eq : q2.errors6 = q1.errors6

/-- Body outcome of `v4.fragment` after `expire_key4_evolved` has settled any
expired slot for the fragment's key. -/
def V4FragBodyEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState R MB) (q : Whole.State) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) .none) q) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ ev1 q1, Whole.Frag4Ev t (wire p.val) (castOf link) ev1 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev1 q1 ∧
      ((IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
          q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6 ∧ q1.paths = q.paths ∧ redirOf s'.host = redirOf s.host) ∨
       (∃ ev2 sg4 q2, V4FragPostStepEvolved c e4 e6 r4 r6 g4 g6 s s' q1 t ev2 sg4 q2 ∧
          q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6 ∧ q1.paths = q.paths))) ∨
  (a = .Held ∧ s'.host.now.val = t ∧
    ∃ ev1 q1, Whole.Frag4Ev t (wire p.val) (castOf link) ev1 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev1 q1 ∧
      Nonempty (V4HeldEvolved c e4 e6 r4 r6 g4 g6 s' q1) ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
      q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6 ∧ q1.paths = q.paths ∧ redirOf s'.host = redirOf s.host) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.discardOverlap4 t (wire p.val) (castOf link)) q' ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
      q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧ q'.paths = q.paths ∧ redirOf s'.host = redirOf s.host)

/-- `ReasmV6Inv` is preserved when appending a V4 key `(k, r_new)` to a subset of `q.reasm`. -/
theorem reasmV6Inv_append_v4 {cfg : HostConfig}
    {qr qrRest : List (Key × Reassembly)} {k : Key} {r_new : Reassembly}
    (hinv6 : ReasmV6Inv cfg qr) (hsub : ∀ e ∈ qrRest, e ∈ qr)
    (hv4 : ∃ sv dv pr i, k = .v4 sv dv pr i) :
    ReasmV6Inv cfg (qrRest ++ [(k, r_new)]) := by
  intro k0 r0 hm hk0
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with h | hpair
  · exact hinv6 k0 r0 (hsub _ h) hk0
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpair
    obtain ⟨_, _, _, _, hk4⟩ := hv4; obtain ⟨_, _, _, hk6⟩ := hk0
    rw [hk4] at hk6; cases hk6

/-- Run `reasm.Reassembly.complete` and (when complete) `v4_reassembled_evolved`. -/
theorem v4_frag_finish_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (hgw_cond : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (hredir4 : r4 = [] ∨ s.host.redirect4_set = false)
    {cfg : HostConfig} (hto : ∀ k0, timeout cfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (key : reasm.Key) (hkv4 : key.version = .V4) (k : Key) (hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i)
    (r_new : Reassembly) (atIdx : Usize) (r_cur : IpReasmF4 R MB)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (rest : List (Key × Reassembly)) (hrest_sub : ∀ e ∈ rest, e ∈ q.reasm)
    (hrinv_c : ReasmInv (StackEffect.Tx.ipMem R MB) cfg r_cur (rest ++ [(k, r_new)]))
    (hslot_c : ∀ ssc bsc,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧ (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches cfg r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new)
    (ev0 : Whole.Ev) (hev0 : Whole.Frag4Ev t (wire p.val) (castOf link) ev0)
    (hstep1 : (¬ ∃ n z', Finished r_new n z') →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev0 { q with reasm := rest ++ [(k, r_new)] })
    (hstep1_held : (∃ n z', Finished r_new n z') →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev0 { q with reasm := rest ++ [(k, r_new)], held := some k }) :
    let host_eff := { s.host with now := eff }
    ∃ a s',
      (do
        let b3 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r_cur atIdx
        if b3 then v4.reassembled (StackEffect.Tx.ipMem R MB) { s with host := host_eff, reasm := r_cur } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := r_cur })) = ok (a, s') ∧
      s'.host.limit.last = s.host.limit.last ∧
      V4FragBodyEvolved c e4 e6 r4 r6 g4 g6 s s' q t link p a := by
  let mem := StackEffect.Tx.ipMem R MB
  intro host_eff
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hslc.slots_ref hslc.memory_ref
  have hsound_new : IpLayerRuns.Sound r_new := IpLayerSound.sound_of_slot hmatch_c hgath_c (hslc.slot_wf atIdx.val hat_lt)
  have hnab_new : r_new.abandoned = false := by
    rcases hmatch_c.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath_c] at hab; cases hab
  have hinv_q1 : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := rest ++ [(k, r_new)] } :=
    ipEvolvedInv_with_reasm_update (hinv.with_now (now' := eff) heff_ge heff_lt) hto hrest_sub hrinv_c hcnt_c hdm_c
      (by rw [hhold_c, hcnt_c]; exact hinv.holdNone) hsound_new hnab_new
  have hinv6_q1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) (rest ++ [(k, r_new)]) :=
    reasmV6Inv_append_v4 hinv6 hrest_sub hk_v4
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hslc.slots_ref, Result.ok.injEq] at hssx; subst hssx; rw [hgath_c]; intro hc; cases hc
  obtain ⟨_, b3, hcomp, hb3_iff⟩ := reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hslc.slots_ref hslc.memory_ref
  cases b3 with
  | false =>
    have hnfin : ¬ ∃ n z', Finished r_new n z' :=
      reasm_incomplete_unfinished hmatch_c hgath_c hrinv_c.wf.dataMaxAligned
        (fun htne => by
          rcases (hslc.slot_wf atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
          · exact absurd hu htne
          · exact hle)
        (fun hc => absurd (hb3_iff.mpr hc) (by simp))
    refine ⟨.Done, { s with host := host_eff, reasm := r_cur }, ?_, rfl,
      Or.inr (Or.inl ⟨rfl, heff_val, ev0, { q with reasm := rest ++ [(k, r_new)] }, hev0, hstep1 hnfin,
        Or.inl ⟨hinv_q1, hinv6_q1, rfl, rfl, rfl, rfl⟩⟩)⟩
    have hcomp' : reasm.Reassembly.complete mem r_cur atIdx = ok false := hcomp
    rw [hcomp', bind_ok]; rfl
  | true =>
    obtain ⟨hhd_ne, htot_ne_c, hall_c⟩ := hb3_iff.mp rfl
    have htot_le_c : (ssc.val[atIdx.val]'hvlc).total.val ≤ r_cur.data_max.val := by
      rcases (hslc.slot_wf atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
      · exact absurd hu htot_ne_c
      · exact hle
    have hblen_c : slotBase r_cur.data_max.val (atIdx.val + 1) ≤ bsc.val.length := by
      have := hslc.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hat_lt) this
    obtain ⟨z_fin, hfin_c, hreasm_c⟩ :=
      reasm_complete_rfc hmatch_c hgath_c hrinv_c.wf.dataMaxAligned hblen_c hhd_ne htot_ne_c htot_le_c hall_c
    have hstep_h := hstep1_held ⟨_, z_fin, hfin_c⟩
    obtain ⟨a', s', hreas⟩ := v4_reassembled_evolved hinv_q1 (by simpa [host_eff, redirOf] using hns) hgw_cond
      (hredir4.imp id (fun hr => Or.inr hr))
      hto hrinv_c eff t atIdx hat_lt ssc bsc hslc.slots_ref hslc.memory_ref hvlc hgath_c
      (by rw [hkey_c, hkv4]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self)
      hmatch_c htot_ne_c hfin_c hreasm_c
    have hrun' : (do
        let b3 ← reasm.Reassembly.complete mem r_cur atIdx
        if b3 then v4.reassembled mem { s with host := host_eff, reasm := r_cur } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := r_cur })) = ok (a', s') := by
      have hcomp' : reasm.Reassembly.complete mem r_cur atIdx = ok true := hcomp
      rw [hcomp', bind_ok]; simp only [↓reduceIte]; exact hreas.run
    refine ⟨a', s', hrun', hreas.limit_last, ?_⟩
    rcases hreas.outcome with ⟨rfl, hhd, hred⟩ | ⟨rfl, ev2, sg4, q2, hsil⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hreas.now_kept]; exact heff_val, ev0,
        { q with reasm := rest ++ [(k, r_new)], held := some k }, hev0, hstep_h, hhd, hinv6_q1,
        rfl, rfl, rfl, hred⟩))
    · refine Or.inr (Or.inl ⟨rfl, by rw [hreas.now_kept]; exact heff_val, ev0,
        { q with reasm := rest ++ [(k, r_new)], held := some k }, hev0, hstep_h,
        Or.inr ⟨ev2, sg4, q2, {
          not_reconfig := hsil.not_reconfig
          route_ok := fun gw hgw => by
            have := hsil.route_ok gw hgw; simpa [host_eff, heff_val] using this
          step := hsil.step, below_nil := hsil.below_nil, above_nil := hsil.above_nil
          up_nil := hsil.up_nil, down_nil := hsil.down_nil, time_ok := hsil.time_ok
          inv := hsil.inv
          v6_entries := by rw [hsil.reasm_eq]; exact fun k0 r0 hm hk0 => hinv6_q1 k0 r0 (List.mem_filter.mp hm).1 hk0
          no_stale := fun hns' => hsil.no_stale (by simpa [host_eff, redirOf] using hns')
          sent4_eq := hsil.sent4_eq, errors6_eq := hsil.errors6_eq }, rfl, rfl, rfl⟩⟩)

/-- `v4.fragment` when `ends` refuses the fragment (past last fragment):
slot is freed and the reassembly is dropped via `.discardOverlap4` or
`Frag4Ev` + `.dropReasm4 k`. -/
theorem v4_frag_past_last_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    {cfg : HostConfig} (hto : ∀ k0, timeout cfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header)
    (endU : Usize) (atIdx : Usize) (r0 r1 : IpReasmF4 R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding)
    (hat_lt0 : atIdx.val < r0.count.val)
    (qr0 qrRest : List (Key × Reassembly)) (key : reasm.Key)
    (hrinv0 : ReasmInv (StackEffect.Tx.ipMem R MB) cfg r0 qr0)
    (ss0 ss1 : Slice reasm.Slot) (bs0 : Slice U8)
    (hss0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length) (q_base : Reassembly)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering) (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hkey_eq : keyOf key = Host.key4 (wire p.val))
    (hmatch0 : SlotMatches cfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) (keyOf key) q_base)
    (hrest_sub : ∀ e ∈ qrRest, e ∈ q.reasm) (hrest_ne : ∀ e ∈ qrRest, e.1 ≠ Host.key4 (wire p.val))
    (hmem_rest_iff : ∀ k0 q0, k0 ≠ Host.key4 (wire p.val) → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest))
    (hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hg_finish : (piece4 (wire p.val)).finish = endU.val) (hg_more : (piece4 (wire p.val)).more = h.more_fragments)
    (hwf1 : ReasmWf (StackEffect.Tx.ipMem R MB) r1)
    (hcnt1 : r1.count = r0.count) (hdm1 : r1.data_max = r0.data_max)
    (hhold1 : r1.holding = r0.holding) (hmem1 : r1.memory = r0.memory)
    (hss1 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1)
    (hss1_len : ss1.length = ss0.length)
    (hm1_iff : h.more_fragments = true →
      (false = true ↔ (ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ endU.val ≤ (ss0.val[atIdx.val]'hvl0).total.val) ∧
      ss1.val = ss0.val)
    (hm0_iff : h.more_fragments = false →
      (false = true ↔
        ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) ∧
        (ss0.val[atIdx.val]'hvl0).reach.val ≤ endU.val) ∧
      (false = false → ss1.val = ss0.val) ∧
      (false = true → True))
    (hstep1_drop : ¬ (piece4 (wire p.val)).PartialOverlap q_base.fragments → ∃ ev1 q1x,
      Whole.Frag4Ev t (wire p.val) (castOf link) ev1 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev1 q1x ∧
      q1x.sent4 = q.sent4 ∧ q1x.errors6 = q.errors6 ∧ q1x.paths = q.paths ∧
      ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices
        { q with reasm := qrRest ++ [(Host.key4 (wire p.val),
          { q_base with
            fragments := q_base.fragments ++ [piece4 (wire p.val)],
            last := if (piece4 (wire p.val)).more then q_base.last else some (piece4 (wire p.val)).finish,
            zero := match q_base.zero with | some z' => some z' | none => zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) (piece4 (wire p.val)) })] }
        (.dropReasm4 (Host.key4 (wire p.val))) q' →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm4 (Host.key4 (wire p.val))) q')
    (discard_overlap : (piece4 (wire p.val)).PartialOverlap q_base.fragments →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.discardOverlap4 t (wire p.val) (castOf link)) { q with reasm := qrRest }) :
    ∃ r2, reasm.Reassembly.free (StackEffect.Tx.ipMem R MB) r1 atIdx = ok r2 ∧
      V4FragBodyEvolved c e4 e6 r4 r6 g4 g6 s { s with host := { s.host with now := eff }, reasm := r2 } q t link p .Done := by
  let k := Host.key4 (wire p.val)
  let g := piece4 (wire p.val)
  let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g
  let r_new : Reassembly :=
    { q_base with
      fragments := q_base.fragments ++ [g],
      last := if g.more then q_base.last else some g.finish,
      zero := match q_base.zero with | some z' => some z' | none => z0 }
  let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_new)] }
  have hG0 := hmatch0.gathering hgath0
  have hss1_ne : ∀ ssx, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
      ∃ (hl : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
        ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hl; omega) := by
    intro ssx hssx; rw [hss1, Result.ok.injEq] at hssx; subst hssx
    have hv : ss1.val = ss0.val := by
      cases hm : h.more_fragments with | true => exact (hm1_iff hm).2 | false => exact (hm0_iff hm).2.1 rfl
    exact ⟨hss1_len, fun i hi _ => by simp only [hv]⟩
  obtain ⟨r2, hfree2, hinv2⟩ := reasm_free_drop_evolved hinv hto eff heff_ge heff_lt
    atIdx r0 r1 qr0 qrRest key k ss0 bs0 hat_lt0 hcnt0 hdm0 hhold0 hrinv0 hss0 hbs0 hvl0 hgath0 hkey0 hkey_eq
    hrest_sub hrest_ne hmem_rest_iff hpw_rest hwf1 hcnt1 hdm1 hhold1 hmem1 hss1_ne
  have hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest := fun k0 r0 hm hk0 => hinv6 k0 r0 (hrest_sub _ hm) hk0
  have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
    simp only [q1, List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hrest_ne x hx))]
  have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) { q with reasm := qrRest } := by
    refine StepDropReasm4Facts.step_of (r := r_new) (mem := List.mem_append_right _ List.mem_cons_self)
      (key_v4 := ⟨_, _, _, _, rfl⟩) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
    cases hm : h.more_fragments with
    | true =>
      have hcond := (hm1_iff hm).1
      simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
      have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
        rcases hG0.total_last with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu hcond.1; exact hl
      exact ⟨.beyondLast g (ss0.val[atIdx.val]'hvl0).total.val {
        mem := List.mem_append_right _ List.mem_cons_self
        last_eq := by dsimp only [r_new]; rw [hg_more, hm]; simp only [↓reduceIte, hlast_eq]
        past := by rw [hg_finish]; exact hcond.2 }⟩
    | false =>
      have hcond := (hm0_iff hm).1
      simp only [Bool.false_eq_true, false_iff] at hcond
      by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
      · rw [hG0.reach_eq] at hreach_lt; unfold Reassembly.reach at hreach_lt
        obtain ⟨f_old, hf_mem, hf_gt⟩ := IpLayerV4.reach_gt_exists q_base.fragments endU.val hreach_lt
        exact ⟨.pastLastFragment g f_old {
          final_mem := List.mem_append_right _ List.mem_cons_self, final := by rw [hg_more]; exact hm
          mem := List.mem_append_left _ hf_mem, past := by rw [hg_finish]; exact hf_gt }⟩
      · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) :=
          fun hc => hcond ⟨hc, by omega⟩
        push Not at hnot_tot
        have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
          rcases hG0.total_last with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu hnot_tot.1; exact hl
        obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
        have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val := fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
        by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
        · exact ⟨.pastLastFragment f_old g {
            final_mem := List.mem_append_left _ hf_mem, final := hf_m0
            mem := List.mem_append_right _ List.mem_cons_self, past := by rw [hf_fin, hg_finish]; exact hlt_t }⟩
        · exact ⟨.pastLastFragment g f_old {
            final_mem := List.mem_append_right _ List.mem_cons_self, final := by rw [hg_more]; exact hm
            mem := List.mem_append_left _ hf_mem, past := by rw [hg_finish, hf_fin]; omega }⟩
  refine ⟨r2, hfree2, ?_⟩
  by_cases overlap : g.PartialOverlap q_base.fragments
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, heff_val, { q with reasm := qrRest }, discard_overlap overlap,
      hinv2, hinv6_rest, rfl, rfl, rfl, rfl⟩))
  · obtain ⟨ev1, q1x, hev1, hstep1x, hs4x, he6x, hpx, hdrop_lift⟩ := hstep1_drop overlap
    exact Or.inr (Or.inl ⟨rfl, heff_val, ev1, q1x, hev1, hstep1x,
      Or.inr ⟨.dropReasm4 k, none, { q with reasm := qrRest }, {
        not_reconfig := by intro hr; cases hr
        route_ok := fun _ h => by cases h
        step := hdrop_lift _ hdrop_ev
        below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl
        time_ok := Or.inl ⟨rfl, rfl⟩, inv := hinv2, v6_entries := hinv6_rest
        no_stale := fun hns' => by simpa [hpx, redirOf] using hns'
        sent4_eq := hs4x.symm, errors6_eq := he6x.symm }, hs4x, he6x, hpx⟩⟩)

end EvolvedV4FragHelpers

#print axioms ipEvolvedInv_with_reasm_update
#print axioms reasm_free_drop_evolved
#print axioms v4_frag_finish_evolved
#print axioms v4_frag_past_last_evolved

end StackGlue.Poll
