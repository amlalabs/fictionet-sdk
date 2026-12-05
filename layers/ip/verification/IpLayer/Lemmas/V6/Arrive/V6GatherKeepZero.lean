import IpLayer.Lemmas.Sound
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `reach_gt_exists`, `reach_append_singleton`, `foldl_or_append_singleton`, `v6_gather_finish_static_spec`, `v6_gather_finish_spec`, `v6_gather_keep_zero_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

theorem reach_gt_exists (frags : List Fragment) (n : Nat) :
    n < (frags.map Fragment.finish).foldr max 0 →
      ∃ f ∈ frags, n < f.finish := by
  induction frags with
  | nil => intro hlt; simp at hlt
  | cons f fs ih =>
    intro hlt
    simp only [List.map_cons, List.foldr_cons] at hlt
    by_cases hf : n < f.finish
    · exact ⟨f, List.mem_cons_self, hf⟩
    · obtain ⟨f', hm', hlt'⟩ := ih (by omega)
      exact ⟨f', List.mem_cons_of_mem _ hm', hlt'⟩

theorem reach_append_singleton (frags : List Fragment) (g : Fragment) :
    ((frags ++ [g]).map Fragment.finish).foldr max 0 =
      max ((frags.map Fragment.finish).foldr max 0) g.finish := by
  induction frags with
  | nil => simp
  | cons f fs ih =>
    simp only [List.cons_append, List.map_cons, List.foldr_cons, ih]
    omega

theorem foldl_or_append_singleton (codes : List Nat) (c : Nat) :
    (codes ++ [c]).foldl (fun acc x => acc ||| 2 ^ x) 0 =
      (codes.foldl (fun acc x => acc ||| 2 ^ x) 0) ||| 2 ^ c := by
  rw [List.foldl_append]; rfl

/-! ## `v6.gather` helpers (`keep_zero`, `finish`) -/

/-- What finishing an IPv6 gather gives: completion runs `v6.reassembled` when the slot is complete; the arrival `a`, state `s'`, and the steps it takes. -/
structure GatherFinishStaticPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (eff : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (atIdx : Usize)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (q1 : Whole.State)
    (host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete mem r_cur atIdx
    if b4 then v6.reassembled mem { host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) = ok (a, s')
  core : HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6 }
  outcome : ((a = .Done ∧
     ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
         q1.sent4 = q.sent4) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ev2 q2,
        SilentStep6 mem c e4 e6 g4 g6 t s' q (ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6))) { q1 with held := some k } ev2 q2))) ∨
    (a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q1 with held := some k }) ∧ q1.sent4 = q.sent4))

/-- Shared tail of `v6.gather`: once the slot matches `q1.reasm`, run `complete` and
(when complete) `v6.reassembled`. -/
theorem v6_gather_finish_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
    ∃ a s',
      GatherFinishStaticPost mem c e4 e6 g4 g6 q eff t k r_new atIdx r_cur q1 host_eff a s' := by
  intro host_eff
  subst hq1_eq
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  have hssc := hslc.slots_ref
  have hbsc := hslc.memory_ref
  have hcntc_le := hslc.count_le
  have hblenc := hslc.memory_fit
  have hswfsc := hslc.slot_wf
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
  have hinv_q1 : IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_cur }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] } :=
    { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
      pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
      groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
      last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
      reasm := hrinv_c,
      reasmV4Ok := by
        intro k0 r0' hm0 hv40
        simp only [List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
        · exfalso
          have hk0_eq : k0 = k := (Prod.mk.inj hpair).1
          obtain ⟨_, _, _, _, hk4⟩ := hv40; obtain ⟨_, _, _, hk6⟩ := hk_v6
          rw [hk0_eq, hk6] at hk4; cases hk4
      owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
      owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
      limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
      sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
      holdNone := by show r_cur.holding = r_cur.count; rw [hhold_c, hcnt_c]; exact hinv_eff.holdNone,
      defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
      frozen := hinv_eff.frozen_of rfl rfl hcnt_c rfl hdm_c,
      sound := by
        intro k0 r0 hm0
        simp only [List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
        · rw [(Prod.mk.inj hpair).2]
          exact IpLayerSound.sound_of_slot hmatch_c hgath_c (hswfsc atIdx.val hat_lt)
      v4Live := by
        intro s0 d0 p0 i0 r0 hm0
        simp only [List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
        · exfalso
          have hk0_eq : Key.v4 s0 d0 p0 i0 = k := (Prod.mk.inj hpair).1
          obtain ⟨_, _, _, hk6⟩ := hk_v6
          rw [hk6] at hk0_eq; cases hk0_eq }
  have hinv6_q1 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6))
      (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)]) :=
    reasmV6Stored_append_v6 (reasmV6Stored_filter hinv6 _) hzok_new hpos_new hkey_new
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hssc, Result.ok.injEq] at hssx; subst hssx
    rw [hgath_c]; intro hc; cases hc
  obtain ⟨hvlc2, b4, hcomp, hb4_iff⟩ :=
    reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hssc hbsc
  cases b4 with
  | false =>
    have hunf_new : ¬ ∃ n z, Finished r_new n z :=
      reasm_incomplete_unfinished hmatch_c hgath_c hrinv_c.wf.dataMaxAligned
        (fun htne => by
          rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
          · exact absurd hu htne
          · exact hle)
        (fun hc => absurd (hb4_iff.mpr hc) (by simp))
    exact ⟨.Done, { host := host_eff, reasm := r_cur },
      { run_ok := by refine v6_step_bind hcomp rfl
        core := hostSameCore_refl host_eff
        outcome := Or.inl ⟨rfl, Or.inl ⟨hinv_q1, hinv6_q1, hunf_new, rfl⟩⟩ }⟩
  | true =>
    obtain ⟨hhd_ne, htot_ne_c, hall_c⟩ := hb4_iff.mp rfl
    have htot_le_c : (ssc.val[atIdx.val]'hvlc).total.val ≤ r_cur.data_max.val := by
      rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
      · exact absurd hu htot_ne_c
      · exact hle
    have hblen_c : slotBase r_cur.data_max.val (atIdx.val + 1) ≤ bsc.val.length := by
      simp only [Slice.length] at hblenc
      exact Nat.le_trans (Nat.mul_le_mul_right _ hat_lt) hblenc
    obtain ⟨z_fin, hfin_c, hreasm_c⟩ :=
      reasm_complete_rfc hmatch_c hgath_c hrinv_c.wf.dataMaxAligned hblen_c hhd_ne htot_ne_c htot_le_c hall_c
    obtain ⟨a', s', hre⟩ :=
      v6_reassembled_static_spec mem c e4 e6 g4 g6 { host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] }
        hinv_q1 (protocolConfig6 (hostOf c e4 e6 g4 g6)) hinv6_q1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2)
        (hkey_new z_fin hfin_c.2.2)
    refine ⟨a', s',
      { run_ok := by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact hre.reassembled_ok
        core := hre.core
        outcome := ?_ }⟩
    rcases hre.outcome with ⟨rfl, hhd_d⟩ | ⟨rfl, ev2, q2, hsilent⟩
    · exact Or.inr ⟨rfl, hhd_d, rfl⟩
    · have htm2 := hsilent.time
      rw [heff_val] at htm2
      exact Or.inl ⟨rfl, Or.inr ⟨⟨_, z_fin, hfin_c⟩, ev2, q2, { hsilent with time := htm2 }⟩⟩

#print axioms v6_gather_finish_static_spec

/-- What finishing an IPv6 gather gives, with the carried reassembly invariant. -/
structure GatherFinishPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (live : Prop) (eff : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (atIdx : Usize)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (q1 : Whole.State)
    (host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete mem r_cur atIdx
    if b4 then v6.reassembled mem { host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) = ok (a, s')
  core : HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6 }
  outcome : ((a = .Done ∧
     ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
         q1.sent4 = q.sent4) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ev2 q2,
        SilentStep6 mem c e4 e6 g4 g6 t s' q (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) { q1 with held := some k } ev2 q2))) ∨
    (a = .Held ∧ V6HeldCarried mem c e4 e6 g4 g6 live s' { q1 with held := some k } ∧ q1.sent4 = q.sent4))

theorem v6_gather_finish_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hzeroLive : live → ∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
    ∃ a s',
      GatherFinishPost mem c e4 e6 g4 g6 q live eff t k r_new atIdx r_cur q1 host_eff a s' := by
  intro host_eff
  have carriedQ1 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm := by
    rw [hq1_eq]
    exact reasmV6Carried_append_v6 (reasmV6Carried_filter hinv6 _) hzok_new hzeroLive hpos_new hkey_new
  obtain ⟨a, s', hfin⟩ := v6_gather_finish_static_spec mem c e4 e6 g4 g6 s q hinv
    hinv6.1 eff t heff_val heff_ge heff_lt key hkv6 k hk_v6 r_new
    hzok_new headerAdmitted hpos_new hkey_new
    atIdx r_cur hat_lt hcnt_c hdm_c hhold_c q1 hq1_eq hrinv_c hslot_c
  refine ⟨a, s',
    { run_ok := hfin.run_ok
      core := hfin.core
      outcome := ?_ }⟩
  rcases hfin.outcome with ⟨done, result⟩ | ⟨held, ⟨data⟩, sent4⟩
  · refine Or.inl ⟨done, ?_⟩
    rcases result with ⟨inv', _, unfinished, sent4⟩ | ⟨finished, ev, q2, silent⟩
    · exact Or.inl ⟨inv', carriedQ1, unfinished, sent4⟩
    · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
        intro t p group position field equal
        have below := silent.below
        rw [equal] at below
        change [Whole.Below.input (.ipv6 p group)] = [] at below
        contradiction
      exact Or.inr ⟨finished, ev, q2,
        { silent with
          table := ⟨silent.table, fun input => reasmV6Entries_of_step silent.step noFragment (carriedQ1.2 input)⟩ }⟩
  · exact Or.inr ⟨held, ⟨data, fun input => reasmV6Inv_filter (carriedQ1.2 input) _⟩, sent4⟩

/-- What keeping the zero-offset fragment's headers gives: the reassembly `r5`,
its slots `ss5` and memory `bs4`, with the slot at `atIdx` matching `r_new`. -/
structure GatherKeepZeroPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (i1 : Usize)
    (f : fictionet_proto_ip.ipv6.Fragment) (data : Slice U8) (atIdx : Usize)
    (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (key : reasm.Key)
    (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8) (hvl0 : atIdx.val < ss0.val.length)
    (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ss5 : Slice reasm.Slot) (bs4 : Slice U8) : Prop where
  run_eq : (∀ (a' : fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken)
       (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
       (k_fin : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb →
          Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb)),
      k_fin r5 = ok (a', s') →
      (do
        let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
        let s1 ← Slice.index_usize s_sl atIdx
        if s1.head = 0#usize then
          let s2 ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
          let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
          let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
          let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
          let i7 := Slice.len data
          let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut slot.zero_quote)
          let s5 ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := i1 }
          let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
          let a := to_slice_mut_back s6
          let s7 := index_mut_back { slot with zero := i7, cast := cast, next := f.next_header, field := h.field, zero_quote := a }
          let t := as_mut_back s7
          k_fin { r4 with slots := t }
        else k_fin r3) = ok (a', s'))
  wf : ReasmWf mem r5
  count : r5.count = r0.count
  data_max : r5.data_max = r0.data_max
  earliest : r5.earliest = r0.earliest
  holding : r5.holding = r0.holding
  slots_ok : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5
  memory_ok : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r5.memory = ok bs4
  slots_len : ss5.length = ss0.length
  memory_len : bs4.length = bs0.length
  slots_other : (∀ (h5l : ss5.length = ss0.length) i (hi : i < ss5.val.length), i ≠ atIdx.val →
      ss5.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at h5l; omega))
  slot_at : (∀ (h5 : atIdx.val < ss5.val.length),
      (ss5.val[atIdx.val]'h5).phase = .Gathering ∧
      (ss5.val[atIdx.val]'h5).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
      (ss5.val[atIdx.val]'h5).key = key)
  memory_other : (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs4.val[pos]? = bs0.val[pos]?)
  slot_matches : (∀ (h5 : atIdx.val < ss5.val.length),
      SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new)
  zero_ok : (∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z)
  zero_destination : (∀ z, r_new.zero = some z → destination6 z.header = destination6 (wire p.val))

/-- Offset-zero first-arrival step of `v6.gather`: saves Per-Fragment headers via
`keep_headers`, copies the 8-byte Fragment header into `slot.zero_quote`, records
`zero`, `cast`, `next`, `field`, and establishes `ReasmWf`, `SlotMatches`, and `V6ZeroOk`. -/
theorem v6_gather_keep_zero_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f i1 : Usize) (f : fictionet_proto_ip.ipv6.Fragment)
    (h40_atf : 40 ≤ at_f.val) (hatf_128 : at_f.val ≤ 128)
    (hi1_val : i1.val = at_f.val + 8) (hi1_le_end : at_f.val + 8 ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hlim_eq : h.end.val = limit6 (wire p.val))
    (hfld_pos : h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val))
    (hv6_p : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hf_next : f.next_header.val = fragNext (wire p.val) at_f.val)
    (hf_more : fragMore (wire p.val) at_f.val = true)
    (hinv_insp : v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val))
    (hinv_fext : ∃ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) ((wire p.val).take (limit6 (wire p.val)))).exts,
      ∃ i, e.ext = .fragment 0 true i)
    (hinv_shift :
      chainUpperAt (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
        (chainUpperAt (fragNext (wire p.val) at_f.val) 0 (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map
          (fun pr => (pr.1, pr.2 + at_f.val + 8)))
    (data : Slice U8)
    (hdata_val : data.val = p.val.slice (at_f.val + 8) h.end.val)
    (hdata_len : data.length = h.end.val - (at_f.val + 8))
    (atIdx : Usize) (r0 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (hdata_le_dm : data.length ≤ r0.data_max.val)
    (key : reasm.Key) (hkv6 : key.version = .V6) (hcanon : KeyCanonical key)
    (k : FictionetSpec.Ip.Host.Key) (hkey_eq : keyOf key = k)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hrnew_z : r_new.zero = some (zero6of (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast)))
    (g : Fragment)
    (hg_start : g.start = 0) (hg_fin : g.finish = data.length) (hg_more : g.more = true)
    (hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4)
    (hg_mem : g ∈ r_new.fragments)
    (ss0 bs0 ss3 bs3 : Slice _)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hss0 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hhd0_u : (ss0.val[atIdx.val]'hvl0).head = 0#usize)
    (hwf3 : ReasmWf mem r3)
    (hat_lt3 : atIdx.val < r3.count.val)
    (hcnt3 : r3.count = r0.count) (hdm3 : r3.data_max = r0.data_max) (hearl3 : r3.earliest = r0.earliest)
    (hhold3 : r3.holding = r0.holding)
    (hss3 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3)
    (hss3_len : ss3.length = ss0.length) (hbs3_len : bs3.length = bs0.length)
    (newTot : Usize) (ecn' : U8) (newReach : Usize)
    (hdata_le_nr : data.length ≤ newReach.val)
    (hss3_set : ss3.val = ss0.val.set atIdx.val
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if pos < data.length then data.val[pos]?
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9)
    (hnot_ab : r_new.abandoned = false)
    (hdl_eq : (ss0.val[atIdx.val]'hvl0).deadline.val = min U64.max (r_new.first + timeout (hostOf c e4 e6 g4 g6) k))
    (hfirst_eq : (ss0.val[atIdx.val]'hvl0).first.val = r_new.first)
    (hto_eq0 : (ss0.val[atIdx.val]'hvl0).timeout_ms.val = timeout (hostOf c e4 e6 g4 g6) k) :
    ∃ (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ss5 : Slice reasm.Slot) (bs4 : Slice U8),
      GatherKeepZeroPost mem c e4 e6 g4 g6 cast p h at_f i1 f data atIdx r0 r3 key k r_new ss0 bs0 hvl0
        r5 ss5 bs4 := by
  have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
  have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
    simp only [hss3_set, List.getElem_set_self]
  have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
    rw [hx, hxv]
  have hsl3_hd0 : (ss3.val[atIdx.val]'hvl3).head = 0#usize := by rw [hsl3_eq]; exact hhd0_u
  obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := at_f } p (by show at_f.val ≤ p.length; omega))
  dsimp only at hs2v hs2l
  have hgath3 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
      ∀ (h0 : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h0).phase = .Gathering := by
    intro ssx hssx h0; rw [hss3, Result.ok.injEq] at hssx; subst hssx; rw [hsl3_eq]; exact hgath0
  obtain ⟨r4, hkeep_post⟩ :=
    reasm_keep_headers_spec mem r3 atIdx s2 hwf3 hat_lt3 (by omega) hgath3
  have hkeep := hkeep_post.ok_eq
  have hwf4 := hkeep_post.wf
  have hcnt4 := hkeep_post.count_eq
  have hdm4 := hkeep_post.data_max_eq
  have hhold4 := hkeep_post.holding_eq
  have hearl4 := hkeep_post.earliest_eq
  have hkeep_rel := hkeep_post.slices_after
  obtain ⟨ss4, bs4, hsl4⟩ := hwf4.memSlices
  have hss4 := hsl4.slots_ref
  have hbs4 := hsl4.memory_ref
  have hcnt4_le := hsl4.count_le
  have hblen4 := hsl4.memory_fit
  have hswfs4 := hsl4.slot_wf
  have hheld4 := hsl4.held_iff
  have huniq4 := hsl4.keys_distinct
  obtain ⟨hss4_len, hbs4_len, hss4_set, hbs4_head, hbs4_tail, hbs4_ot⟩ :=
    hkeep_rel ss3 bs3 ss4 bs4 hss3 hbs3 hss4 hbs4
  have hss4_val := hss4_set hvl3
  have hvl4 : atIdx.val < ss4.val.length := by simp only [Slice.length] at hss4_len; omega
  obtain ⟨ss4_0, backS4, hss4_0, hmutS4, hbackS4⟩ := hwf4.laws.1 r4.slots
  rw [hss4, Result.ok.injEq] at hss4_0; subst hss4_0
  obtain ⟨⟨sl4, backIdx4⟩, hidxMut4, hsl4_eq, hbackIdx4⟩ := ok_of_spec
    (Slice.index_mut_usize_spec ss4 atIdx (by simpa [Slice.length] using hvl4))
  obtain ⟨s5_f, hs5_f, hs5_fv, hs5_fl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_f, «end» := i1 } p
      (by show at_f.val ≤ i1.val; omega) (by show i1.val ≤ p.length; omega))
  dsimp only at hs5_fv hs5_fl
  have hs5_len8 : s5_f.length = 8 := by omega
  obtain ⟨s6_c, hs6_c, hs6_eq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sl4.zero_quote.to_slice s5_f
      (by simp [Array.to_slice, Slice.length, hs5_len8]))
  let zq' := Array.from_slice sl4.zero_quote s6_c
  have hzq'_val : zq'.val = s5_f.val := by
    have h1 := Array.from_slice_val sl4.zero_quote s6_c (by rw [show s6_c.val.length = s6_c.length from rfl, hs6_eq]; simp [hs5_len8])
    rw [h1, hs6_eq]
  let sl5 : reasm.Slot := { sl4 with zero := Slice.len data, cast := cast, next := f.next_header, field := h.field, zero_quote := zq' }
  let ss5 := backIdx4 sl5
  let r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb := { r4 with slots := backS4 ss5 }
  have hss5_val : ss5.val = ss4.val.set atIdx.val sl5 := by
    dsimp only [ss5]; rw [hbackIdx4]; exact Slice.set_val_eq ss4 atIdx sl5
  have hss5_len : ss5.length = ss4.length := by simp only [Slice.length, hss5_val, List.length_set]
  have hss5_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5 :=
    hbackS4 ss5 hss5_len
  have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
  have hsl4_fields : sl4 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach, head := Slice.len s2 } := by
    simp only [hsl4_eq, hss4_val, List.getElem_set_self, hsl3_eq]
  have hsl4_gath : sl4.phase = .Gathering := by rw [hsl4_fields]; exact hgath0
  have hsl4_nf : sl4.phase ≠ .Free := by rw [hsl4_gath]; intro hc; cases hc
  have hwf5 : ReasmWf mem r5 := by
    refine
      { hwf4 with
        memSlices := ⟨ss5, bs4,
          { slots_ref := hss5_ref,
            memory_ref := hbs4,
            count_le := by rw [hss5_len]; exact hcnt4_le,
            memory_fit := hblen4,
            slot_wf := ?_,
            held_iff := ?_,
            keys_distinct := ?_ }⟩ }
    · intro i hi
      have hili : i < ss5.val.length := Nat.lt_of_lt_of_le hi (by rw [← Slice.length, hss5_len]; exact hcnt4_le)
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]
        have hwas := hswfs4 atIdx.val hi
        dsimp only [sl5]
        refine
          { blocks01 := hwas.blocks01
            freeClean := fun hf => absurd hf hsl4_nf
            reachBound := by dsimp only; rw [hsl4_eq]; exact hwas.reachBound
            headBound := fun _ => by dsimp only; rw [hsl4_eq]; exact hwas.headBound (by rw [← hsl4_eq]; exact hsl4_nf)
            zeroBound := fun _ => by show data.length ≤ sl4.reach.val; rw [hsl4_fields]; exact hdata_le_nr
            totalBound := fun _ => by dsimp only; rw [hsl4_eq]; exact hwas.totalBound (by rw [← hsl4_eq]; exact hsl4_nf)
            tailClean := fun _ b hb1 hb2 => by dsimp only at hb1; rw [hsl4_eq] at hb1; exact hwas.tailClean (by rw [← hsl4_eq]; exact hsl4_nf) b hb1 hb2
            keyCanon := fun _ => by show KeyCanonical sl4.key; rw [hsl4_fields]; dsimp only; rw [hkey0]; exact hcanon }
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hswfs4 i hi
    · intro i hi
      have hili : i < ss5.val.length := Nat.lt_of_lt_of_le hi (by rw [← Slice.length, hss5_len]; exact hcnt4_le)
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]; dsimp only [sl5]; rw [hsl4_eq]; exact hheld4 atIdx.val hi
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hheld4 i hi
    · intro i j hi hj hne hacti hactj
      have hili : i < ss5.val.length := Nat.lt_of_lt_of_le hi (by rw [← Slice.length, hss5_len]; exact hcnt4_le)
      have hilj : j < ss5.val.length := Nat.lt_of_lt_of_le hj (by rw [← Slice.length, hss5_len]; exact hcnt4_le)
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]] at hacti ⊢
      rw [show ss5.val[j]'hilj = (ss4.val.set atIdx.val sl5)[j]'(by rw [← hss5_val]; exact hilj) by simp only [hss5_val]] at hactj ⊢
      by_cases hii : i = atIdx.val
      · subst hii; rw [List.getElem_set_self] at hacti ⊢; rw [List.getElem_set_ne hne] at hactj ⊢
        dsimp only [sl5] at hacti ⊢; rw [hsl4_eq] at hacti ⊢; exact huniq4 atIdx.val j hi hj hne hacti hactj
      · by_cases hji : j = atIdx.val
        · subst hji; rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_self] at hactj ⊢
          dsimp only [sl5] at hactj ⊢; rw [hsl4_eq] at hactj ⊢; exact huniq4 i atIdx.val hi hj hne hacti hactj
        · rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_ne (Ne.symm hji)] at hactj ⊢
          exact huniq4 i j hi hj hne hacti hactj
  have hhead_bs4 : slotHeadBytes bs4 r0.data_max.val atIdx.val at_f.val = s2.val := by
    rw [← hs2l]; simpa [hdm3] using hbs4_head
  have hbs4_data_same : ∀ pos < r0.data_max.val,
      bs4.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := by
    intro pos hpos
    exact hbs4_tail (slotBase r0.data_max.val atIdx.val + 128 + pos)
      (by rw [hdm3]; omega)
      (by rw [hdm3]; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul]; omega)
  have hbs4_blk_same : ∀ b < r0.data_max.val / 8,
      bs4.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := by
    intro b hb
    have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
    exact hbs4_tail (slotBlocksOff r0.data_max.val atIdx.val + b)
      (by rw [hdm3]; unfold slotBlocksOff; omega)
      (by rw [hdm3]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil]; omega)
  have hslot_data_eq : slotDataBytes bs4 r0.data_max.val atIdx.val data.length = data.val := by
    unfold slotDataBytes
    have hsb4 : slotBase r0.data_max.val atIdx.val + 128 + data.length ≤ bs4.val.length := by
      have hat_lt4 : atIdx.val < r4.count.val := by rw [hcnt4]; exact hat_lt3
      have hbl := Nat.le_trans (Nat.mul_le_mul_right (slotBytesNat r4.data_max.val) hat_lt4) hblen4
      have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
      unfold slotBase slotBytesNat at hbl ⊢; rw [hdm4, hdm3] at hbl; rw [Nat.succ_mul, hceil] at hbl; rw [hceil]
      simp only [Slice.length] at hbl; omega
    apply List.ext_getElem
    · rw [List.slice_length]; have : data.val.length = data.length := rfl; omega
    · intro j hj1 hj2
      have hj_lt : j < data.length := by simpa [Slice.length] using hj2
      have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
        (slotBase r0.data_max.val atIdx.val + 128 + data.length) j bs4.val ⟨hsb4, by omega⟩
      have h2 := hbs4_data_same j (by omega)
      have h3 := hbs3_dt j (by omega)
      simp only [hj_lt, ↓reduceIte] at h3
      rw [List.getElem?_eq_getElem hj1] at h1
      rw [List.getElem?_eq_getElem hj2] at h3
      exact Option.some.inj (h1.trans (h2.trans h3))
  have hs2_w : wire s2.val = (wire p.val).take at_f.val := by
    rw [hs2v]; unfold List.slice; simp [List.drop_zero, wire_take]
  have hzq'_w : wire zq'.val = ((wire p.val).drop at_f.val).take 8 := by
    rw [hzq'_val, hs5_fv, hi1_val]; unfold List.slice; simp [wire_take, wire_drop]
  have hdata_w : wire data.val = ((wire p.val).drop (at_f.val + 8)).take (h.end.val - (at_f.val + 8)) := by
    rw [hdata_val]; unfold List.slice; simp [wire_take, wire_drop]
  have hcat_inv : wire s2.val ++ wire zq'.val ++ wire data.val = (wire p.val).take (limit6 (wire p.val)) := by
    rw [hs2_w, hzq'_w, hdata_w, ← hlim_eq]
    have hsplit1 : (wire p.val).take at_f.val ++ ((wire p.val).drop at_f.val).take 8 = (wire p.val).take (at_f.val + 8) := by
      have := List.take_add (l := wire p.val) (i := at_f.val) (j := 8); exact this.symm
    have hsplit2 : (wire p.val).take (at_f.val + 8) ++ ((wire p.val).drop (at_f.val + 8)).take (h.end.val - (at_f.val + 8)) =
        (wire p.val).take h.end.val := by
      have := List.take_add (l := wire p.val) (i := at_f.val + 8) (j := h.end.val - (at_f.val + 8))
      rw [show at_f.val + 8 + (h.end.val - (at_f.val + 8)) = h.end.val by omega] at this
      exact this.symm
    rw [hsplit1, hsplit2]
  have hmatch5_sl5 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs4 atIdx.val sl5 k r_new := by
    dsimp only [sl5]
    refine
      { keyEq := by show k = keyOf sl4.key; rw [hsl4_fields]; dsimp only; rw [hkey0, hkey_eq]
        keyCanon := by show KeyCanonical sl4.key; rw [hsl4_fields]; dsimp only; rw [hkey0]; exact hcanon
        phaseMatch := Or.inl ⟨hsl4_gath, hnot_ab⟩
        deadlineEq := by show sl4.deadline.val = _; rw [hsl4_fields]; exact hdl_eq
        firstEq := by show sl4.first.val = _; rw [hsl4_fields]; exact hfirst_eq
        timeoutEq := by show sl4.timeout_ms.val = _; rw [hsl4_fields]; exact hto_eq0
        lastWitness := fun _ => hlw_new
        gathering := fun _ => ?_ }
    refine
      { total_last := by show (sl4.total = _ ∧ _) ∨ _; rw [hsl4_fields]; exact htot1
        reach_eq := by show sl4.reach.val = _; rw [hsl4_fields]; exact hreach_new
        fragments_ok := hfrags_new
        blocks_marked := fun b hb => by rw [hbs4_blk_same b hb]; exact hblks_new b hb
        data_held := fun pos hcov => by
          have hpos_lt : pos < r0.data_max.val := by
            obtain ⟨f0, hf0, _, hhi0⟩ := hcov; have := (hfrags_new f0 hf0).2.2.1; omega
          obtain ⟨f', hf', u, hu, hfb⟩ := hdat_new pos hcov
          exact ⟨f', hf', u, by rw [hbs4_data_same pos hpos_lt]; exact hu, hfb⟩
        ecn_eq := by show sl4.ecn.val = _; rw [hsl4_fields]; exact hecn'_fold
        ecn_no_mix := by show (sl4.ecn.val &&& 9) ≠ 9; rw [hsl4_fields]; exact hecn'_nmix
        head_zero_iff :=
          ⟨fun h0 => by
            change sl4.head.val = 0 at h0; rw [hsl4_fields] at h0; dsimp only at h0
            rw [Slice.len_val, hs2l] at h0; omega,
           fun h0 => by rw [hrnew_z] at h0; cases h0⟩
        zero_kept := fun z hz => ?_ }
    rw [hrnew_z, Option.some.injEq] at hz; subst hz
    have hsl4_hd : sl4.head.val = at_f.val := by rw [hsl4_fields]; dsimp only; rw [Slice.len_val, hs2l]
    have hsl4_key : sl4.key = key := by rw [hsl4_fields]; exact hkey0
    refine ⟨by show 0 < sl4.head.val; omega, by show sl4.head.val ≤ 128; omega,
      by show (cast != .Unicast) = (linkOf cast != .unicast); cases cast <;> simp [linkOf, bne], ?_⟩
    rw [hsl4_key, hkv6]; dsimp only [zero6of]
    refine ⟨hdata_le_dm, hf_next, rfl,
      by rw [hsl4_hd, hhead_bs4, hs2_w, hf_next],
      by rw [hsl4_hd, hhead_bs4, show (Slice.len data).val = data.length from rfl, hslot_data_eq, hcat_inv],
      ?_, ⟨g, hg_mem, hg_start, hg_fin, hg_more⟩⟩
    have hb1 : byteAt (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) 1 =
        byteAt (wire p.val) 1 := by
      unfold byteAt
      rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega),
        List.getElem?_take_of_lt (by omega)]
    rw [hb1]; exact List.mem_map.mpr ⟨g, hg_mem, hg_ecn⟩
  have hzok_new : ∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z := by
    intro z hz
    rw [hrnew_z, Option.some.injEq] at hz; subst hz
    have hwl : (wire p.val).length = p.length := wire_length p.val
    have htake_len : ((wire p.val).take at_f.val).length = at_f.val := by rw [List.length_take, hwl]; omega
    have hinv_len : ((wire p.val).take (limit6 (wire p.val))).length = limit6 (wire p.val) := by
      rw [List.length_take, hwl]; omega
    have hpre_atf := v6_fixed_header_prefix (wire p.val) at_f.val h40_atf (by omega)
    have hpre_inv := v6_fixed_header_prefix (wire p.val) (limit6 (wire p.val)) (by omega) (by omega)
    have hhdr_src : source6 (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) =
        source6 (wire p.val) := by
      have h1 : ∀ j, 8 ≤ j → j < 24 →
          (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val)))[j]? =
            (wire p.val)[j]? := fun j hlo hhi => by
        rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega), List.getElem?_take_of_lt (by omega)]
      unfold source6 slice; apply List.ext_getElem
      · rw [List.length_take, List.length_drop, List.length_set, htake_len, List.length_take, List.length_drop, hwl]; omega
      · intro j hj1 hj2
        have hj16 : j < 16 := by simp [List.length_take, List.length_drop, List.length_set, htake_len] at hj1; omega
        have hg1 := List.getElem?_eq_getElem hj1; have hg2 := List.getElem?_eq_getElem hj2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hg1 hg2
        exact Option.some.inj (hg1.symm.trans ((h1 (8 + j) (by omega) (by omega)).trans hg2))
    have hhdr_dst : destination6 (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) =
        destination6 (wire p.val) :=
      zero6of_destination (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val
        (cast != .Unicast) h40_atf (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos
    have hinv_src : source6 ((wire p.val).take (limit6 (wire p.val))) = source6 (wire p.val) := by
      have h40l : 40 ≤ (wire p.val).length := by omega
      rw [source6_eq _ (by omega), source6_eq _ h40l, hpre_inv.source]
    have hinv_dst : destination6 ((wire p.val).take (limit6 (wire p.val))) = destination6 (wire p.val) := by
      have h40l : 40 ≤ (wire p.val).length := by omega
      rw [destination6_eq _ (by omega), destination6_eq _ h40l, hpre_inv.destination]
    have headerAdmitted : Addressed6 (hostOf c e4 e6 g4 g6)
        (zero6of (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
          at_f.val h.field.val (cast != .Unicast)).header := by
      dsimp only [zero6of]
      unfold Addressed6 at haddr ⊢
      rw [hhdr_src, hhdr_dst]
      exact haddr
    have invokingAdmitted : Addressed6 (hostOf c e4 e6 g4 g6)
        ((wire p.val).take (limit6 (wire p.val))) := by
      unfold Addressed6 at haddr ⊢
      rw [hinv_src, hinv_dst]
      exact haddr
    refine
      { head40 := by simp [zero6of, htake_len]; exact h40_atf
        fieldPos := by simp [zero6of, htake_len]; exact hfld_pos
        headerV6 := by
          dsimp only [zero6of]; unfold v6Version byteAt
          rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega),
            List.getElem?_take_of_lt (by omega)]
          exact hv6_p
        headerSource := ⟨headerAdmitted.fields.src_not_multicast, headerAdmitted.fields.src_not_loopback⟩
        headerAddr := headerAdmitted
        inv40 := by dsimp only [zero6of]; omega
        invV6 := by dsimp only [zero6of]; rw [hpre_inv.version]; exact hv6_p
        invDestination := addressed6_static_dst_props (hostOf c e4 e6 g4 g6)
          ((wire p.val).take (limit6 (wire p.val))) (by rw [hinv_len]; omega) invokingAdmitted
        invAddr := invokingAdmitted
        invInspect := by dsimp only [zero6of]; rw [hinv_insp, hinv_len]
        invFragExt := by dsimp only [zero6of]; exact hinv_fext
        invUpperShift := by
          dsimp only [zero6of]
          rw [hinv_insp, List.length_set, htake_len]
          exact hinv_shift }
  refine ⟨r5, ss5, bs4,
    { run_eq := ?_
      wf := hwf5
      count := hcnt4.trans hcnt3
      data_max := hdm4.trans hdm3
      earliest := hearl4.trans hearl3
      holding := hhold4.trans hhold3
      slots_ok := hss5_ref
      memory_ok := hbs4
      slots_len := hss5_len.trans (hss4_len.trans hss3_len)
      memory_len := hbs4_len.trans hbs3_len
      slots_other := ?_
      slot_at := ?_
      memory_other := ?_
      slot_matches := ?_
      zero_ok := hzok_new
      zero_destination := ?_ }⟩
  · intro a' s' k_fin hkfin
    refine v6_step_bind hss3 (v6_step_bind hsl3_idx ?_)
    simp only [hsl3_hd0, ↓reduceIte]
    refine v6_step_bind hs2 (v6_step_bind hkeep (v6_step_bind hmutS4 (v6_step_bind hidxMut4 ?_)))
    simp only [lift, Array.to_slice_mut, bind_ok]
    refine v6_step_bind hs5_f (v6_step_bind hs6_c hkfin)
  · intro _ i hi hne
    simp only [hss5_val, List.getElem_set_ne (Ne.symm hne), hss4_val, hss3_set]
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    exact ⟨by rw [hg5]; exact hsl4_gath,
      by rw [hg5]; show sl4.deadline = _; rw [hsl4_fields],
      by rw [hg5]; show sl4.key = key; rw [hsl4_fields]; exact hkey0⟩
  · intro j hjne pos hp1 hp2
    exact (hbs4_ot j hjne pos (by rw [hdm3]; exact hp1) (by rw [hdm3]; exact hp2)).trans (hbs3_ot j hjne pos hp1 hp2)
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    rw [hg5]; exact hmatch5_sl5
  · intro z stored
    rw [hrnew_z, Option.some.injEq] at stored
    subst z
    exact zero6of_destination (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val
      (cast != .Unicast) h40_atf (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos

#print axioms v6_gather_keep_zero_spec

theorem v6_gather_nonfirst_slot_match
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (atIdx startU endU newTot newReach : Usize)
    (ecn' : U8) (key : reasm.Key) (k : FictionetSpec.Ip.Host.Key)
    (q_base r_new : FictionetSpec.Ip.Host.Reassembly) (g : Fragment)
    (ss0 ss3 : Slice reasm.Slot) (bs0 bs3 : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hvl0 : atIdx.val < ss0.val.length) (hvl3 : atIdx.val < ss3.val.length)
    (hblen0 : r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length)
    (hbs3_len : bs3.length = bs0.length)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hkv6 : key.version = .V6) (hcanon : KeyCanonical key) (hkey_eq : keyOf key = k)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hq_nab : q_base.abandoned = false)
    (hmatch0 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) k q_base)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hnov : ¬ ∃ h0 ∈ q_base.fragments, Overlap g h0)
    (hg_start : g.start = startU.val) (hg_finish : g.finish = endU.val)
    (hstart_lt_end : startU.val < endU.val)
    (hrnew_frags : r_new.fragments = q_base.fragments ++ [g])
    (hrnew_first : r_new.first = q_base.first)
    (hrnew_ab : r_new.abandoned = q_base.abandoned)
    (hrnew_z : r_new.zero = q_base.zero)
    (hsl3_eq : ss3.val[atIdx.val]'hvl3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
      bs3.val[pos]? = bs0.val[pos]?)
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if startU.val ≤ pos ∧ pos < endU.val then (bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ (x : Nat), r_new.last = some x → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = x)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧ f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9) :
    SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new := by
  have hG0 := hmatch0.gathering hgath0
  have hhd0_0 := hG0.head_zero_iff
  have hzero0 := hG0.zero_kept
  rw [hsl3_eq]
  refine
    { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
      keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
      phaseMatch := Or.inl ⟨hgath0, by rw [hrnew_ab]; exact hq_nab⟩
      deadlineEq := by show (ss0.val[atIdx.val]'hvl0).deadline.val = min U64.max (r_new.first + _); rw [hrnew_first]; exact hmatch0.deadlineEq
      firstEq := by show (ss0.val[atIdx.val]'hvl0).first.val = r_new.first; rw [hrnew_first]; exact hmatch0.firstEq
      timeoutEq := hmatch0.timeoutEq
      lastWitness := fun _ => hlw_new
      gathering := fun _ => ?_ }
  refine
    { total_last := htot1
      reach_eq := hreach_new
      fragments_ok := hfrags_new
      blocks_marked := hblks_new
      data_held := hdat_new
      ecn_eq := hecn'_fold
      ecn_no_mix := hecn'_nmix
      head_zero_iff := by rw [hrnew_z]; exact hhd0_0
      zero_kept := fun z hz => ?_ }
  rw [hrnew_z] at hz
  obtain ⟨hpos, hle128, hlg, hv6m⟩ := hzero0 z hz
  refine ⟨hpos, hle128, hlg, ?_⟩
  rw [hkey0, hkv6] at hv6m ⊢
  obtain ⟨hzle, hnx, hfl, hzh, hinv_z, hecn_f, ⟨f0, hf0_m, hf0_s, hf0_f, hf0_more⟩⟩ := hv6m
  have hhead_same : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
      slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
    unfold slotHeadBytes
    have hsb : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
      have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hblen0
      unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul] at hsb0
      simp only [Slice.length] at hsb0; omega
    have hsb3 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs3.val.length := by
      simp only [Slice.length] at hbs3_len; omega
    apply List.ext_getElem
    · simp only [List.slice_length, hbs3_len]
    · intro j hj1 hj2
      have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by
        rw [List.slice_length] at hj1
        have : min (slotBase r0.data_max.val atIdx.val + 128) bs3.val.length =
            slotBase r0.data_max.val atIdx.val + 128 := Nat.min_eq_left hsb3
        omega
      have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
        (slotBase r0.data_max.val atIdx.val + 128) j bs3.val ⟨hsb3, by omega⟩
      have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
        (slotBase r0.data_max.val atIdx.val + 128) j bs0.val ⟨hsb, by omega⟩
      have h3 := hbs3_hd (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j) (by omega) (by omega)
      rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
      exact Option.some.inj (h1.trans (h3.trans h2.symm))
  have hzero_le_start : (ss0.val[atIdx.val]'hvl0).zero.val ≤ startU.val := by
    by_contra hlt
    have hf0_pos : f0.start < f0.finish := hqbase_pos f0 hf0_m
    exact hnov ⟨f0, hf0_m, Or.inl ⟨by rw [hg_start, hg_finish]; exact hstart_lt_end, hf0_pos,
      by rw [hg_start, hf0_f]; omega, by rw [hf0_s, hg_finish]; omega⟩⟩
  have hdata_same : slotDataBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).zero.val =
      slotDataBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).zero.val := by
    unfold slotDataBytes
    have hsb : slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val ≤ bs0.val.length := by
      have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hblen0
      have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
      unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul, hceil] at hsb0; rw [hceil]
      simp only [Slice.length] at hsb0; omega
    have hsb3 : slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val ≤ bs3.val.length := by
      simp only [Slice.length] at hbs3_len; omega
    apply List.ext_getElem
    · simp only [List.slice_length, hbs3_len]
    · intro j hj1 hj2
      have hj_lt : j < (ss0.val[atIdx.val]'hvl0).zero.val := by
        rw [List.slice_length] at hj1
        have : min (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) bs3.val.length =
            slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val := Nat.min_eq_left hsb3
        omega
      have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
        (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) j bs3.val ⟨hsb3, by omega⟩
      have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
        (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) j bs0.val ⟨hsb, by omega⟩
      have h3 := hbs3_dt j (by omega)
      have hnot_in : ¬ (startU.val ≤ j ∧ j < endU.val) := by omega
      simp only [hnot_in, ↓reduceIte] at h3
      rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
      exact Option.some.inj (h1.trans (h3.trans h2.symm))
  refine ⟨hzle, hnx, hfl, by rw [hhead_same]; exact hzh, by rw [hhead_same, hdata_same]; exact hinv_z,
    by rw [hrnew_frags, List.map_append, List.mem_append]; exact Or.inl hecn_f,
    ⟨f0, by rw [hrnew_frags]; exact List.mem_append_left _ hf0_m, hf0_s, hf0_f, hf0_more⟩⟩

/-! ## `v6.gather` -/

theorem hostOf_limit4_ge {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := by
  have := hostOf_mtu4_ge_576 hok
  unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]; omega

/-- An IPv6 fragment taken in (`frag6`) and done with: the step from `q`, then `IpInv` with
`s'` or the silent step that follows. -/
structure FragDone6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) (eff : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop) : Prop where
  done : a = .Done
  clock : s'.host.now.val = t
  core : HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6 }
  next : ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.frag6 t (wire p.val) (cast != .Unicast) at_f.val field) q1 ∧
      ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ tableOk q1.reasm ∧ q1.sent4 = q.sent4) ∨
       (∃ ev2 q2, SilentStep6 mem c e4 e6 g4 g6 t s' q tableOk q1 ev2 q2))

/-- An IPv6 fragment taken in (`frag6`) whose reassembly is held, by name. -/
structure FragHeld6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) (eff : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Whole.State → Prop) : Prop where
  held : a = .Held
  clock : s'.host.now.val = t
  core : HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6 }
  next : ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.frag6 t (wire p.val) (cast != .Unicast) at_f.val field) q1 ∧
      heldOk s' q1 ∧ q1.sent4 = q.sent4

/-- What the arrival of an IPv6 fragment does from the state `s`, `q` that remains once the reassembly of its
key past its deadline has ended (see `FragBody` for IPv4). -/
abbrev FragBody6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) (eff : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop :=
      ReasmV6Inv (hostOf c e4 e6 g4 g6))
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Whole.State → Prop :=
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (cast != .Unicast) .none) q) ∨
  FragDone6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' tableOk ∨
  FragHeld6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' heldOk

/-- Changing only retained certificates preserves the same source events,
returned state and completed or held disposition. -/
theorem FragBody6.map
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {eff : U64} {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {at_f : Usize} {field : Nat}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State}
    {a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken}
    {before after : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop}
    {heldBefore heldAfter : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Whole.State → Prop}
    (tableMap : ∀ qr, before qr → after qr)
    (heldMap : ∀ state log, heldBefore state log → heldAfter state log)
    (body : FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' before heldBefore) :
    FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' after heldAfter := by
  rcases body with drop | done | held
  · exact Or.inl drop
  · obtain ⟨q1, step, result⟩ := done.next
    refine Or.inr (Or.inl { done := done.done, clock := done.clock, core := done.core, next := ⟨q1, step, ?_⟩ })
    rcases result with ⟨inv', table, sent4⟩ | ⟨ev, q2, silent⟩
    · exact Or.inl ⟨inv', tableMap _ table, sent4⟩
    · exact Or.inr ⟨ev, q2, { silent with table := tableMap _ silent.table }⟩
  · obtain ⟨q1, step, data, sent4⟩ := held.next
    exact Or.inr (Or.inr
      { held := held.held, clock := held.clock, core := held.core, next := ⟨q1, step, heldMap _ _ data, sent4⟩ })

#print axioms FragBody6.map

end IpLayerV6
