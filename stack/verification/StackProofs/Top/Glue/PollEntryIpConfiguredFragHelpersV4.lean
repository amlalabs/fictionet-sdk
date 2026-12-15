import StackProofs.Top.Glue.PollEntryIpConfiguredReasmCompleteV4
import IpLayer.Lemmas.V4.Arrive.V4Fragment

/-! Configured IPv4 fragment reassembly (`v4.fragment`) and full IPv4 arrival
(`v4.arrive`) directly on `IpConfiguredInv` with live static routes (`r4`, `r6`),
retained legacy IPv4 owed frames, and retained legacy IPv4 reassemblies:
- `v4_fragment_configured`: merges the retained reassembly config with the
  current effective host config (`mergeReasmCfg`), preserving all existing
  legacy IPv4 and live IPv6 slots while admitting new fragments at the current
  effective address set,
- `v4_arrive_configured`: complete native `v4.arrive` for arbitrary `now : U64`
  (malformed, unaddressed/acquiring, whole datagrams, and fragments). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4FragHelpers

variable {R MB : Usize}

abbrev IpReasmF4 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Replace `s.reasm` with `r_cur` and `q.reasm` with `rest ++ [(k, r_new)]` in `IpConfiguredInv`. -/
theorem ipConfiguredInv_with_reasm_update
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {reasmCfg : HostConfig}
    (hto : ∀ k0, timeout reasmCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    {r_cur : IpReasmF4 R MB} {rest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {k : FictionetSpec.Ip.Host.Key} {r_new : FictionetSpec.Ip.Host.Reassembly}
    (hrest_sub : ∀ e ∈ rest, e ∈ q.reasm)
    (hr_cur : ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg r_cur (rest ++ [(k, r_new)]))
    (hcnt : r_cur.count = s.reasm.count) (hdm : r_cur.data_max = s.reasm.data_max)
    (hhold : r_cur.holding = r_cur.count)
    (hsound_new : IpLayerRuns.Sound r_new) (hnab_new : r_new.abandoned = false) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with reasm := r_cur } { q with reasm := rest ++ [(k, r_new)] } where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl
  addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take
  groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := hinv.last4; last4Redir := hinv.last4Redir; redirGateway := hinv.redirGateway; last6 := hinv.last6
  reasm := ⟨reasmCfg, hto, hr_cur⟩
  owed := hinv.owed; icmpCountHalf := hinv.icmpCountHalf
  icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax
  owedWire := hinv.owedWire; owedOk6 := hinv.owedOk6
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

/-- Build `ReasmInv mem cfg` when only slot `atIdx` changed (same phase/deadline/key)
and memory outside slot `atIdx` is unchanged. -/
theorem reasm_inv_update_at
    (cfg : HostConfig) (atIdx : Usize) (r0 r_cur : IpReasmF4 R MB)
    (qr0 qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (ss0 ssc : Slice reasm.Slot) (bs0 bsc : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hrinv0 : ReasmInv (StackEffect.Tx.ipMem R MB) cfg r0 qr0)
    (hss0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hkey_eq : keyOf key = k)
    (hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest))
    (hrest_ne : ∀ e ∈ qrRest, e.1 ≠ k)
    (hpw1 : (qrRest ++ [(k, r_new)]).Pairwise (fun a b => a.1 ≠ b.1))
    (hwf_c : ReasmWf (StackEffect.Tx.ipMem R MB) r_cur)
    (hcnt_c : r_cur.count = r0.count) (hdm_c : r_cur.data_max = r0.data_max)
    (hearl_c : r_cur.earliest = r0.earliest)
    (hssc : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc)
    (hbsc : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc)
    (hsscl : ssc.length = ss0.length) (hbscl : bsc.length = bs0.length)
    (hother_s : ∀ i (hi : i < ssc.val.length), i ≠ atIdx.val →
      ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega))
    (hat_c : ∀ (h : atIdx.val < ssc.val.length),
      (ssc.val[atIdx.val]'h).phase = .Gathering ∧
      (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
      (ssc.val[atIdx.val]'h).key = key ∧
      SlotMatches cfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_new)
    (hother_b : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) :
    ReasmInv (StackEffect.Tx.ipMem R MB) cfg r_cur (qrRest ++ [(k, r_new)]) := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨ss0', bs0', hsl0⟩ := hrinv0.wf.memSlices
  have hs0' := hsl0.slots_ref; rw [hss0, Result.ok.injEq] at hs0'; subst ss0'
  have hb0' := hsl0.memory_ref; rw [hbs0, Result.ok.injEq] at hb0'; subst bs0'
  obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
  refine ⟨hwf_c, hpw1, fun ss1 bs1 hss1 hbs1 => ?_⟩
  rw [hssc, Result.ok.injEq] at hss1; subst hss1
  rw [hbsc, Result.ok.injEq] at hbs1; subst hbs1
  have hvl_c : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  have hcnt0_le := hsl0.count_le
  have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
    rw [hearl_c, hcnt_c, hearl0]
    have htake_eq : ssc.val.take r0.count.val =
        (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvl_c) := by
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_set]
        have hl : ssc.val.length = ss0.val.length := by simpa [Slice.length] using hsscl
        rw [hl]) fun i hi1 hi2 => ?_
      have hi_lt : i < r0.count.val := by rw [List.length_take] at hi1; omega
      have hi_ssc : i < ssc.val.length := by simp only [Slice.length] at hsscl hcnt0_le; omega
      simp only [List.getElem_take, List.getElem_set]
      by_cases heq : atIdx.val = i
      · subst heq; simp only [↓reduceIte]
      · simp only [heq, ↓reduceIte]; exact hother_s i hi_ssc (Ne.symm heq)
    have hlt_take : atIdx.val < (ss0.val.take r0.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega
    obtain ⟨hp, hd, _, _⟩ := hat_c hvl_c
    rw [htake_eq]
    exact (minWake_set_same_wake (ss0.val.take r0.count.val) atIdx.val (ssc.val[atIdx.val]'hvl_c) hlt_take
      (by simp only [List.getElem_take, slotWakeOpt, hp, hgath0, hd])).symm
  refine ⟨hearl_eq, ?_, ?_⟩
  · intro i hi hilen hact
    rw [hcnt_c] at hi
    by_cases heq : i = atIdx.val
    · subst heq
      obtain ⟨_, _, hk_c, hmt_c⟩ := hat_c hilen
      refine ⟨r_new, by rw [hk_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
      rw [hdm_c, hk_c, hkey_eq]; exact hmt_c
    · have hi0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
      have hs_eq := hother_s i hilen heq
      rw [hs_eq] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hi0 hact
      have hkne : keyOf (ss0.val[i]'hi0).key ≠ k := fun heqk =>
        hsl0.keys_distinct i atIdx.val hi hat_lt0 heq hact (by rw [hgath0]; rfl)
          (keyOf_inj hmt0.keyCanon (by
            have h0 := (hact_qr0 atIdx.val hat_lt0 hvl0 (by rw [hgath0]; rfl)).choose_spec.2
            exact h0.keyCanon) (heqk.trans (by rw [hkey0, hkey_eq])))
      refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
      rw [hdm_c]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i heq) hmt0
  · intro k0 q0 hm0
    simp only [List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · have hkne : k0 ≠ k := hrest_ne (k0, q0) hm_r
      obtain ⟨i, hi, hi0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
      have hne : i ≠ atIdx.val := fun heq => by
        subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hic : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
      refine ⟨i, by rw [hcnt_c]; exact hi, hic, by rw [hother_s i hic hne]; exact hact, ?_⟩
      rw [hdm_c, hother_s i hic hne]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i hne) hmt0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hp_c, _, _, hmt_c⟩ := hat_c hvl_c
      exact ⟨atIdx.val, by rw [hcnt_c]; exact hat_lt0, hvl_c, by rw [hp_c]; rfl, by rw [hdm_c]; exact hmt_c⟩

/-- Freeing slot `atIdx` from any intermediate `r_x` (whose memory and slots
other than `atIdx` match `r0`) restores `IpConfiguredInv` on `qrRest`. -/
theorem reasm_free_drop_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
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
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff }, reasm := r_f }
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
  have hinv_eff := hinv.with_now eff heff_ge heff_lt
  refine ⟨r_f, hfree.ok_eq, {
    memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk, pmax := hinv_eff.pmax.frame rfl rfl rfl,
    addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
    groups4Len := hinv_eff.groups4Len, groups4Take := hinv_eff.groups4Take,
    groups6Len := hinv_eff.groups6Len, groups6Take := hinv_eff.groups6Take,
    last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir,
    redirGateway := hinv_eff.redirGateway, last6 := hinv_eff.last6,
    reasm := ⟨cfg, hto, hfree.inv⟩, owed := hinv_eff.owed,
    icmpCountHalf := hinv_eff.icmpCountHalf, icmpSizeMtu := hinv_eff.icmpSizeMtu,
    icmpSizeMax := hinv_eff.icmpSizeMax, owedWire := hinv_eff.owedWire, owedOk6 := hinv_eff.owedOk6,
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

/-- Run `reasm.Reassembly.complete` and (when complete) `v4_reassembled_configured`. -/
theorem v4_frag_finish_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hredir_gw : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    {cfg : HostConfig} (hto : ∀ k0, timeout cfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv4 : key.version = .V4) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (atIdx : Usize) (r_cur : IpReasmF4 R MB)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (rest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hrest_sub : ∀ e ∈ rest, e ∈ q.reasm)
    (hrinv_c : ReasmInv (StackEffect.Tx.ipMem R MB) cfg r_cur (rest ++ [(k, r_new)]))
    (hslot_c : ∀ ssc bsc,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧ (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches cfg r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff := { s.host with now := eff }
    ∃ a s',
      (do
        let b3 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r_cur atIdx
        if b3 then v4.reassembled (StackEffect.Tx.ipMem R MB) { s with host := host_eff, reasm := r_cur } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := r_cur })) = ok (a, s') ∧
      s'.host.limit.last = s.host.limit.last ∧ s'.host.now.val = eff.val ∧
      ((a = .Done ∧ ∃ q', q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧ q'.held = none ∧
          IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' q') ∨
       (a = .Held ∧ Nonempty (V4HeldConfigured c e4 e6 r4 r6 g4 g6 s' { q with reasm := rest ++ [(k, r_new)], held := some k }))) := by
  let mem := StackEffect.Tx.ipMem R MB
  intro host_eff
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hslc.slots_ref hslc.memory_ref
  have hsound_new : IpLayerRuns.Sound r_new := IpLayerSound.sound_of_slot hmatch_c hgath_c (hslc.slot_wf atIdx.val hat_lt)
  have hnab_new : r_new.abandoned = false := by
    rcases hmatch_c.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath_c] at hab; cases hab
  have hinv_q1 : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := rest ++ [(k, r_new)] } :=
    ipConfiguredInv_with_reasm_update (hinv.with_now eff heff_ge heff_lt) hto hrest_sub hrinv_c hcnt_c hdm_c
      (by rw [hhold_c, hcnt_c]; exact hinv.holdNone) hsound_new hnab_new
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hslc.slots_ref, Result.ok.injEq] at hssx; subst hssx; rw [hgath_c]; intro hc; cases hc
  obtain ⟨_, b3, hcomp, hb3_iff⟩ := reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hslc.slots_ref hslc.memory_ref
  cases b3 with
  | false =>
    exact ⟨.Done, { s with host := host_eff, reasm := r_cur }, by
      have hcomp' : reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r_cur atIdx = ok false := hcomp
      rw [hcomp', bind_ok]; rfl, rfl, rfl,
      Or.inl ⟨rfl, { q with reasm := rest ++ [(k, r_new)] }, rfl, rfl, hinv.heldNone, hinv_q1⟩⟩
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
    obtain ⟨a', s', hreas⟩ := v4_reassembled_configured hinv_q1 hredir_gw hto hrinv_c eff atIdx hat_lt ssc bsc
      hslc.slots_ref hslc.memory_ref hvlc hgath_c (by rw [hkey_c, hkv4]) k r_new z_fin
      (List.mem_append_right _ List.mem_cons_self) hmatch_c htot_ne_c hfin_c hreasm_c
    refine ⟨a', s', by
      have hcomp' : reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r_cur atIdx = ok true := hcomp
      rw [hcomp', bind_ok]; simp only [↓reduceIte]; exact hreas.run,
      hreas.limit_last, by rw [hreas.now_kept], ?_⟩
    rcases hreas.outcome with ⟨rfl, hhd⟩ | ⟨rfl, q', _, hs4', he6', hhd', hinv'⟩
    · exact Or.inr ⟨rfl, hhd⟩
    · exact Or.inl ⟨rfl, q', hs4', he6', hhd', hinv'⟩

end V4FragHelpers

#print axioms ipConfiguredInv_with_reasm_update
#print axioms reasm_inv_update_at
#print axioms reasm_free_drop_configured
#print axioms v4_frag_finish_configured

end StackGlue.Poll
