import IpLayerV6Reasm
import IpLayerV6EndSlot
import IpLayerSound

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

Proves:
* `v6_gather_spec`: 100% unconditional IPv6 fragment gathering against
  `Whole.Step.recv6` (early drops) and `Whole.Step.frag6` (with optional
  `abandon`, `dropReasm6`, `completeReasm6`, `completeReasmIcmp6`,
  `completeReasmReject6`, or `Arrival.Held` with `V6HeldData`);
* `v6_deliver_spec`: 100% unconditional IPv6 delivery (non-ICMP transport
  packets NEVER bail out on `icmp.len >= icmp.count`; only accepted ICMPv6
  packets may bail out);
* `v6_arrive_spec`: 100% unconditional IPv6 arrival matching `v4_arrive_spec`
  and preserving `IpInv ∧ ReasmV6Inv` (zero `Arrive6Ok`, zero `NoAtomicFragment6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

private theorem reach_gt_exists (frags : List Fragment) (n : Nat) :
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

private theorem reach_append_singleton (frags : List Fragment) (g : Fragment) :
    ((frags ++ [g]).map Fragment.finish).foldr max 0 =
      max ((frags.map Fragment.finish).foldr max 0) g.finish := by
  induction frags with
  | nil => simp
  | cons f fs ih =>
    simp only [List.cons_append, List.map_cons, List.foldr_cons, ih]
    omega

private theorem foldl_or_append_singleton (codes : List Nat) (c : Nat) :
    (codes ++ [c]).foldl (fun acc x => acc ||| 2 ^ x) 0 =
      (codes.foldl (fun acc x => acc ||| 2 ^ x) 0) ||| 2 ^ c := by
  rw [List.foldl_append]; rfl

/-! ## `v6.gather` helpers (`keep_zero`, `finish`) -/

/-- Shared tail of `v6.gather`: once the slot matches `q1.reasm`, run `complete` and
(when complete) `v6.reassembled`. -/
theorem v6_gather_finish_static_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with now := eff }
    ∃ a s',
      (do
        let b4 ← reasm.Reassembly.complete mem r_cur atIdx
        if b4 then v6.reassembled mem { host := host_eff, reasm := r_cur } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe))) = ok (a, s') ∧
      HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6 } ∧
      ((a = .Done ∧
        ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
            q1.sent4 = q.sent4) ∨
         ((∃ n z, Finished r_new n z) ∧ ∃ ev2 q2,
           Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q1 with held := some k } ev2 q2 ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev2 = [] ∧
           ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = none ∨
            (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = some t) ∧
           IpInv mem c e4 e6 g4 g6 s' q2 ∧ ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q2.reasm ∧ q2.sent4 = q.sent4))) ∨
       (a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q1 with held := some k }) ∧ q1.sent4 = q.sent4)) := by
  intro host_eff
  subst hq1_eq
  obtain ⟨ssc, bsc, hssc, hbsc, hcntc_le, hblenc, hswfsc, _, _⟩ := hrinv_c.wf.memSlices
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := ipInv_with_now hinv eff heff_ge
  have hinv_q1 : IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_cur }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] } :=
    { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
      pmax := hinv_eff.pmax, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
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
      by refine v6_step_bind hcomp rfl, hostSameCore_refl host_eff,
      Or.inl ⟨rfl, Or.inl ⟨hinv_q1, hinv6_q1, hunf_new, rfl⟩⟩⟩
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
    obtain ⟨a', s', hreasm_op, hcore', hres'⟩ :=
      v6_reassembled_static_spec mem c e4 e6 g4 g6 { host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] }
        hinv_q1 (protocolConfig6 (hostOf c e4 e6 g4 g6)) hinv6_q1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2)
        (hkey_new z_fin hfin_c.2.2)
    refine ⟨a', s', by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact hreasm_op, hcore', ?_⟩
    rcases hres' with ⟨rfl, hhd_d⟩ | ⟨rfl, ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩
    · exact Or.inr ⟨rfl, hhd_d, rfl⟩
    · rw [heff_val] at htm2
      exact Or.inl ⟨rfl, Or.inr ⟨⟨_, z_fin, hfin_c⟩, ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩⟩

#print axioms v6_gather_finish_static_spec

private theorem v6_gather_finish_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hzeroLive : live → ∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with now := eff }
    ∃ a s',
      (do
        let b4 ← reasm.Reassembly.complete mem r_cur atIdx
        if b4 then v6.reassembled mem { host := host_eff, reasm := r_cur } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe))) = ok (a, s') ∧
      HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6 } ∧
      ((a = .Done ∧
        ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
            q1.sent4 = q.sent4) ∨
         ((∃ n z, Finished r_new n z) ∧ ∃ ev2 q2,
           Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q1 with held := some k } ev2 q2 ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev2 = [] ∧
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev2 = [] ∧
           ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = none ∨
            (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = some t) ∧
           IpInv mem c e4 e6 g4 g6 s' q2 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q2.reasm ∧ q2.sent4 = q.sent4))) ∨
       (a = .Held ∧ V6HeldCarried mem c e4 e6 g4 g6 live s' { q1 with held := some k } ∧ q1.sent4 = q.sent4)) := by
  intro host_eff
  have carriedQ1 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm := by
    rw [hq1_eq]
    exact reasmV6Carried_append_v6 (reasmV6Carried_filter hinv6 _) hzok_new hzeroLive hpos_new hkey_new
  obtain ⟨a, s', run, core, result⟩ := v6_gather_finish_static_spec mem c e4 e6 g4 g6 s q hinv
    hinv6.1 eff t heff_val heff_ge key hkv6 k hk_v6 r_new
    hzok_new headerAdmitted hpos_new hkey_new
    atIdx r_cur hat_lt hcnt_c hdm_c hhold_c q1 hq1_eq hrinv_c hslot_c
  refine ⟨a, s', run, core, ?_⟩
  rcases result with ⟨done, result⟩ | ⟨held, ⟨data⟩, sent4⟩
  · refine Or.inl ⟨done, ?_⟩
    rcases result with ⟨inv', _, unfinished, sent4⟩ |
      ⟨finished, ev, q2, step, below, above, up, down, time, inv', stored, sent4⟩
    · exact Or.inl ⟨inv', carriedQ1, unfinished, sent4⟩
    · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
        intro t p group position field equal
        rw [equal] at below
        change [Whole.Below.input (.ipv6 p group)] = [] at below
        contradiction
      exact Or.inr ⟨finished, ev, q2, step, below, above, up, down, time, inv',
        ⟨stored, fun input => reasmV6Entries_of_step step noFragment (carriedQ1.2 input)⟩, sent4⟩
  · exact Or.inr ⟨held, ⟨data, fun input => reasmV6Inv_filter (carriedQ1.2 input) _⟩, sent4⟩

/-- Offset-zero first-arrival step of `v6.gather`: saves Per-Fragment headers via
`keep_headers`, copies the 8-byte Fragment header into `slot.zero_quote`, records
`zero`, `cast`, `next`, `field`, and establishes `ReasmWf`, `SlotMatches`, and `V6ZeroOk`. -/
private theorem v6_gather_keep_zero_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
    (atIdx : Usize) (r0 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
    ∃ (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ss5 : Slice reasm.Slot) (bs4 : Slice U8),
      (∀ (a' : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
         (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
         (k_fin : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe →
            Result (fictionet_core.layer.Arrival
              (fictionet_interface_datagrams.Up
                (fictionet_interface_datagrams.Datagram (Slice U8))
                (fictionet_interface_datagrams.Errored (Slice U8)))
              fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)),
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
          else k_fin r3) = ok (a', s')) ∧
      ReasmWf mem r5 ∧ r5.count = r0.count ∧ r5.data_max = r0.data_max ∧ r5.earliest = r0.earliest ∧
      r5.holding = r0.holding ∧
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5 ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r5.memory = ok bs4 ∧
      ss5.length = ss0.length ∧ bs4.length = bs0.length ∧
      (∀ (h5l : ss5.length = ss0.length) i (hi : i < ss5.val.length), i ≠ atIdx.val →
        ss5.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at h5l; omega)) ∧
      (∀ (h5 : atIdx.val < ss5.val.length),
        (ss5.val[atIdx.val]'h5).phase = .Gathering ∧
        (ss5.val[atIdx.val]'h5).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
        (ss5.val[atIdx.val]'h5).key = key) ∧
      (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
        pos < slotBase r0.data_max.val (j + 1) → bs4.val[pos]? = bs0.val[pos]?) ∧
      (∀ (h5 : atIdx.val < ss5.val.length),
        SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new) ∧
      (∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z) ∧
      (∀ z, r_new.zero = some z → destination6 z.header = destination6 (wire p.val)) := by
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
  obtain ⟨r4, hkeep, hwf4, hcnt4, hdm4, hhold4, hearl4, hkeep_rel⟩ :=
    reasm_keep_headers_spec mem r3 atIdx s2 hwf3 hat_lt3 (by omega) hgath3
  obtain ⟨ss4, bs4, hss4, hbs4, hcnt4_le, hblen4, hswfs4, hheld4, huniq4⟩ := hwf4.memSlices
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
  let r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r4 with slots := backS4 ss5 }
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
      { laws := hwf4.laws
        dataMaxBound := hwf4.dataMaxBound
        dataMaxAligned := hwf4.dataMaxAligned
        holdingBound := hwf4.holdingBound
        memSlices := ⟨ss5, bs4, hss5_ref, hbs4, by rw [hss5_len]; exact hcnt4_le, hblen4, ?_, ?_, ?_⟩ }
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
    refine ⟨by show (sl4.total = _ ∧ _) ∨ _; rw [hsl4_fields]; exact htot1,
      by show sl4.reach.val = _; rw [hsl4_fields]; exact hreach_new,
      hfrags_new,
      fun b hb => by rw [hbs4_blk_same b hb]; exact hblks_new b hb,
      fun pos hcov => by
        have hpos_lt : pos < r0.data_max.val := by
          obtain ⟨f0, hf0, _, hhi0⟩ := hcov; have := (hfrags_new f0 hf0).2.2.1; omega
        obtain ⟨f', hf', u, hu, hfb⟩ := hdat_new pos hcov
        exact ⟨f', hf', u, by rw [hbs4_data_same pos hpos_lt]; exact hu, hfb⟩,
      by show sl4.ecn.val = _; rw [hsl4_fields]; exact hecn'_fold,
      by show (sl4.ecn.val &&& 9) ≠ 9; rw [hsl4_fields]; exact hecn'_nmix,
      ⟨fun h0 => by change sl4.head.val = 0 at h0; rw [hsl4_fields] at h0; dsimp only at h0; rw [Slice.len_val, hs2l] at h0; omega,
       fun h0 => by rw [hrnew_z] at h0; cases h0⟩,
      fun z hz => ?_⟩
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
      rw [source6_eq _ (by omega), source6_eq _ h40l, hpre_inv.2.1]
    have hinv_dst : destination6 ((wire p.val).take (limit6 (wire p.val))) = destination6 (wire p.val) := by
      have h40l : 40 ≤ (wire p.val).length := by omega
      rw [destination6_eq _ (by omega), destination6_eq _ h40l, hpre_inv.2.2.1]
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
        headerSource := ⟨headerAdmitted.2.2.1, headerAdmitted.2.2.2.1⟩
        headerAddr := headerAdmitted
        inv40 := by dsimp only [zero6of]; omega
        invV6 := by dsimp only [zero6of]; rw [hpre_inv.1]; exact hv6_p
        invDestination := addressed6_static_dst_props (hostOf c e4 e6 g4 g6)
          ((wire p.val).take (limit6 (wire p.val))) (by rw [hinv_len]; omega) invokingAdmitted
        invAddr := invokingAdmitted
        invInspect := by dsimp only [zero6of]; rw [hinv_insp, hinv_len]
        invFragExt := by dsimp only [zero6of]; exact hinv_fext
        invUpperShift := by
          dsimp only [zero6of]
          rw [hinv_insp, List.length_set, htake_len]
          exact hinv_shift }
  refine ⟨r5, ss5, bs4, ?_, hwf5, hcnt4.trans hcnt3, hdm4.trans hdm3, hearl4.trans hearl3, hhold4.trans hhold3,
    hss5_ref, hbs4, hss5_len.trans (hss4_len.trans hss3_len), hbs4_len.trans hbs3_len,
    ?_, ?_, ?_, ?_, hzok_new, ?_⟩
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

private theorem v6_gather_nonfirst_slot_match {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (atIdx startU endU newTot newReach : Usize)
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
  obtain ⟨_, _, _, _, _, _, _, hhd0_0, hzero0⟩ := hmatch0.gathering hgath0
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
  refine ⟨htot1, hreach_new, hfrags_new, hblks_new, hdat_new, hecn'_fold, hecn'_nmix,
    by rw [hrnew_z]; exact hhd0_0, fun z hz => ?_⟩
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

private theorem hostOf_limit4_ge {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := by
  have := hostOf_mtu4_ge_576 hok
  unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]; omega

/-- What the arrival of an IPv6 fragment does from the state `s`, `q` that remains once the reassembly of its
key past its deadline has ended (see `FragBody` for IPv4). -/
abbrev FragBody6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) (eff : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop :=
      ReasmV6Inv (hostOf c e4 e6 g4 g6))
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe → Whole.State → Prop :=
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (cast != .Unicast) .none) q) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6 } ∧
    ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.frag6 t (wire p.val) (cast != .Unicast) at_f.val field) q1 ∧
      ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ tableOk q1.reasm ∧ q1.sent4 = q.sent4) ∨
       (∃ ev2 q2,
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 ev2 q2 ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev2 = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev2 = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev2 = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev2 = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = some t) ∧
         IpInv mem c e4 e6 g4 g6 s' q2 ∧ tableOk q2.reasm ∧ q2.sent4 = q.sent4))) ∨
  (a = .Held ∧ s'.host.now.val = t ∧
    HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6 } ∧
    ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.frag6 t (wire p.val) (cast != .Unicast) at_f.val field) q1 ∧
      heldOk s' q1 ∧ q1.sent4 = q.sent4)

/-- Changing only retained certificates preserves the same source events,
returned state and completed or held disposition. -/
theorem FragBody6.map {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {eff : U64} {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {at_f : Usize} {field : Nat}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    {a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken}
    {before after : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop}
    {heldBefore heldAfter : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe → Whole.State → Prop}
    (tableMap : ∀ qr, before qr → after qr)
    (heldMap : ∀ state log, heldBefore state log → heldAfter state log)
    (body : FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' before heldBefore) :
    FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' after heldAfter := by
  rcases body with drop | ⟨done, clock, core, q1, step, result⟩ | ⟨held, clock, core, q1, step, data, sent4⟩
  · exact Or.inl drop
  · refine Or.inr (Or.inl ⟨done, clock, core, q1, step, ?_⟩)
    rcases result with ⟨inv', table, sent4⟩ |
      ⟨ev, q2, next, below, above, up, down, time, inv', table, sent4⟩
    · exact Or.inl ⟨inv', tableMap _ table, sent4⟩
    · exact Or.inr ⟨ev, q2, next, below, above, up, down, time, inv', tableMap _ table, sent4⟩
  · exact Or.inr (Or.inr ⟨held, clock, core, q1, step, heldMap _ _ data, sent4⟩)

#print axioms FragBody6.map

/-- **Specification of `v6.gather`** on a decoded IPv6 fragment (`h.tail = .Fragment at_f`): the fragment is
dropped, or `Ip::expire_key` first ends the reassembly of its key when its deadline has come, and then
`FragBody6`. -/
theorem v6_gather_carried_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', v6.gather mem s now cast p h at_f = ok (a, s') ∧
      ∃ s1 q0 pre, ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now) s s1 q q0 pre
          (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) ∧
        IpInv mem c e4 e6 g4 g6 s1 q0 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q0.reasm ∧ q0.sent4 = q.sent4 ∧
        FragBody6 mem c e4 e6 g4 g6 t (if now > s.host.now then now else s.host.now) cast p at_f h.field.val
          s1 q0 a s' (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) := by
  obtain ⟨h40_atf, hatf8_le, hend_le, hlim_eq, hfld_pos, hpl65, hwf_frag, hqueue, hzero_props⟩ :=
    decode_fragment_props c e4 e6 g4 g6 p h at_f hdec htail
  have hwf6 : WellFormed6 (wire p.val) :=
    ⟨by simpa [wire_length] using h40, hv6, by
      have hlim_def : 40 + payloadLength6 (wire p.val) = limit6 (wire p.val) := rfl
      have : (wire p.val).length = p.length := wire_length p.val
      omega⟩
  have hnot_acc : ∀ pr pos, ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos := by
    intro pr pos hacc; have := hacc.2.2; rw [hwf_frag] at this; cases this
  have hstep_drop_all : ∀ q' : Whole.State,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.recv6 (wire p.val) (cast != .Unicast) .none) q' :=
    fun q' => ⟨Or.inl ⟨fun ⟨pr, pos, hacc, _⟩ => hnot_acc pr pos hacc, fun ⟨pos, hacc⟩ => hnot_acc 58 pos hacc⟩, rfl⟩
  have hstep_drop := hstep_drop_all q
  obtain ⟨of, hfrag_op, hfrag_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  cases of with
  | none =>
    exact ⟨.Done, s, by unfold v6.gather; exact v6_step_bind hfrag_op rfl, s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop⟩⟩
  | some f =>
    obtain ⟨_, hf_next_drop, hf_off_drop, hf_more_drop, hf_id_drop⟩ := hfrag_spec
    have hbyte_drop : ∀ k, byteAt ((wire p.val).drop at_f.val) k = byteAt (wire p.val) (at_f.val + k) := fun k => by
      unfold byteAt; rw [List.getElem?_drop]
    have hbe16_drop : be16 ((wire p.val).drop at_f.val) 2 = be16 (wire p.val) (at_f.val + 2) := by
      unfold be16 beNat; simp [List.range_succ, hbyte_drop]
    have hbe32_drop : be32 ((wire p.val).drop at_f.val) 4 = be32 (wire p.val) (at_f.val + 4) := by
      unfold be32 beNat; simp [List.range_succ, hbyte_drop]
    have hf_next : f.next_header.val = fragNext (wire p.val) at_f.val := by
      unfold fragNext; rw [← Nat.add_zero at_f.val, ← hbyte_drop 0]; exact hf_next_drop
    have hf_off : f.offset.val = fragOffset (wire p.val) at_f.val := by
      unfold fragOffset; rw [← hbe16_drop]; exact hf_off_drop
    have hf_more : f.more = fragMore (wire p.val) at_f.val := by
      unfold fragMore; rw [← hbe16_drop]; exact hf_more_drop
    have hf_id : f.identification.val = fragId (wire p.val) at_f.val := by
      unfold fragId; rw [← hbe32_drop]; exact hf_id_drop
    have hfo_lt : f.offset.val < 8192 := by
      rw [hf_off]; unfold fragOffset
      have hbe_lt : be16 (wire p.val) (at_f.val + 2) < 65536 := by
        unfold be16 beNat
        rw [show List.range 2 = [0, 1] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have h0 : byteAt (wire p.val) (at_f.val + 2) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2]? with | none => simp | some x => simpa using x.toNat_lt
        have h1 : byteAt (wire p.val) (at_f.val + 2 + 1) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2 + 1]? with | none => simp | some x => simpa using x.toNat_lt
        omega
      omega
    have h65536_max : (65536 : Nat) ≤ Usize.max := by clear * -; scalar_tac
    have hp_max : p.length ≤ Usize.max := by scalar_tac
    let foU : Usize := UScalar.cast .Usize f.offset
    have hfoU_val : foU.val = f.offset.val := U16.cast_Usize_val_eq f.offset
    obtain ⟨startU, hstart_op, hstart_val⟩ := ok_of_spec
      (UScalar.mul_spec (x := foU) (y := 8#usize) (by rw [UScalar.max_USize_eq, show (8#usize : Usize).val = 8 from rfl]; omega))
    have hstart_eq : startU.val = 8 * fragOffset (wire p.val) at_f.val := by
      rw [hstart_val, hfoU_val, hf_off]; exact Nat.mul_comm _ 8
    obtain ⟨i1, hi1_op, hi1_val⟩ := ok_of_spec
      (Usize.add_spec (x := at_f) (y := 8#usize) (Nat.le_trans (Nat.le_trans hatf8_le hend_le) hp_max))
    obtain ⟨data, hdata_op, hdata_val, hdata_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := i1, «end» := h.end } p
        (by show i1.val ≤ h.end.val; rw [hi1_val, show (8#usize : Usize).val = 8 from rfl]; omega) hend_le)
    dsimp only at hdata_val hdata_len
    rw [hi1_val] at hdata_val hdata_len
    have hdata_w : wire data.val = slice (wire p.val) (at_f.val + 8) (limit6 (wire p.val) - (at_f.val + 8)) := by
      rw [hdata_val, ← hlim_eq]; unfold slice List.slice; simp [wire_take, wire_drop]
    obtain ⟨bemp, hbemp_op, hbemp_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
    by_cases hemp : bemp = true
    · exact ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hemp, ↓reduceIte], s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop⟩⟩
    have hbemp_f : bemp = false := Bool.eq_false_iff.mpr hemp
    have hdl_pos : 0 < data.length := by
      by_contra h0; have := hbemp_iff.mpr (by omega); rw [hbemp_f] at this; cases this
    by_cases hgt_hd : at_f > reasm.HEAD
    · exact ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd], s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop⟩⟩
    have hatf_128 : at_f.val ≤ 128 := by
      have : ¬ (128 < at_f.val) := fun hc => hgt_hd (by show (reasm.HEAD : Usize).val < at_f.val; simp [reasm.HEAD]; omega)
      omega
    by_cases hgt_dm : Slice.len data > s.reasm.data_max
    · exact ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm], s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop⟩⟩
    have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
      have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac)
      omega
    obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec
      (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
    by_cases hgt_rem : startU > remU
    · exact ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte], s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop⟩⟩
    have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
      have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac)
      rw [hrem_val, Slice.len_val] at this; omega
    let eff : U64 := if now > s.host.now then now else s.host.now
    have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = t := by rw [ht]; dsimp only [eff]; split_ifs with hgt <;> scalar_tac
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val, ht]; exact Nat.le_max_right _ _
    have hdm_b := hinv.reasm.wf.dataMaxBound
    obtain ⟨endU, hend_op, hend_val⟩ := ok_of_spec
      (UScalar.add_spec (x := startU) (y := Slice.len data) (by rw [UScalar.max_USize_eq]; show startU.val + data.length ≤ _; omega))
    have hend_eq : endU.val = startU.val + data.length := hend_val
    let key : reasm.Key :=
      { source := h.source, destination := h.destination, id := f.identification, version := .V6, protocol := 0#u8 }
    have hcanon : KeyCanonical key := rfl
    have hsrc_nb : source6 (wire p.val) = natBytes 16 h.source.val := by
      rw [source6_eq _ (by simpa [wire_length] using h40), hsrc]
    have hdst_nb : destination6 (wire p.val) = natBytes 16 h.destination.val := by
      rw [destination6_eq _ (by simpa [wire_length] using h40), hdst]
    have hkey_eq : keyOf key = FictionetSpec.Ip.Host.Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val) := by
      unfold keyOf; dsimp only [key]; rw [← hsrc_nb, ← hdst_nb, hf_id]
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := by
      rw [hkey_eq]; unfold timeout v6.REASSEMBLY_MS; rfl
    have hto_eq_o := hto_eq
    -- `Ip::expire_key` ends the reassembly of this key when its deadline has come; from here on `s`, `q` are
    -- the state that remains.
    rename' s => s_o, q => q_o, hinv => hinv_o, hinv6 => hinv6_o
    obtain ⟨s, q, pre, hexp_op, hpre, hinv, hinv6, hcntx, hdmx, hholdx, hcfgx, hnowx, hs4x, hpre_id, hsub, hkey_fresh⟩ :=
      expire_key6_carried_spec mem c e4 e6 g4 g6 s_o q_o hinv_o live hinv6_o hunf key hcanon rfl eff heff_ge
    have heff_ge : s.host.now.val ≤ eff.val := hnowx
    have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.1
    have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hdmx]; exact hfit_dm_o
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := hto_eq_o
    have hdm_pos : 0 < s.reasm.data_max.val := by
      have h1 := hinv.frozen.2.2
      have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := hostOf_limit4_ge hinv.cfgOk
      omega
    have hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he => hunf e (hsub e he)
    have fin : (∃ a s', v6.gather mem s_o now cast p h at_f = ok (a, s') ∧
          FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f h.field.val s q a s'
            (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)) →
        ∃ a s', v6.gather mem s_o now cast p h at_f = ok (a, s') ∧
          ∃ s1 q0 pre, ArrivalPre6 mem c e4 e6 g4 g6 (if now > s_o.host.now then now else s_o.host.now) s_o s1 q_o q0 pre
              (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) ∧
            IpInv mem c e4 e6 g4 g6 s1 q0 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q0.reasm ∧ q0.sent4 = q_o.sent4 ∧
            FragBody6 mem c e4 e6 g4 g6 t (if now > s_o.host.now then now else s_o.host.now) cast p at_f h.field.val
              s1 q0 a s' (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) :=
      fun ⟨a, s', hr, body⟩ => ⟨a, s', hr, s, q, pre, hpre, hinv, hinv6, hs4x, body⟩
    obtain ⟨atIdx, r0, hslot_for, hat_le, hcnt0, hdm0, hhold0, hfull0, hopen0⟩ :=
      v4_slot_for_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key eff v6.REASSEMBLY_MS
        hinv.reasm hcanon hinv.holdNone hdm_pos hto_eq
    by_cases hat_eq : atIdx = r0.count
    · obtain ⟨hr0_eq, _⟩ := hfull0 (by rw [hat_eq, hcnt0])
      exact fin ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        refine v6_step_bind heff_ok (v6_step_bind hend_op (v6_step_bind hexp_op (v6_step_bind hslot_for ?_)))
        change (if atIdx = r0.count then _ else _) = _; simp only [hat_eq, ↓reduceIte, hr0_eq],
        Or.inl ⟨rfl, rfl, hstep_drop_all q⟩⟩
    · have hat_lt : atIdx.val < s.reasm.count.val := by
        have : atIdx.val ≠ s.reasm.count.val := fun e => hat_eq (UScalar.eq_of_val_eq (by rw [hcnt0]; exact e))
        omega
      have hat_lt0 : atIdx.val < r0.count.val := by rw [hcnt0]; exact hat_lt
      obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hopen0 hat_lt
      obtain ⟨ss0, bs0, hss0, hbs0, hcnt0_le, hblen0, hswfs0, hheld0, huniq0⟩ := hrinv0.wf.memSlices
      obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hss0 hbs0
      let k := FictionetSpec.Ip.Host.Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
      let g := piece6 (wire p.val) (limit6 (wire p.val)) at_f.val
      let z0 := zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast) g
      let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
      have hg_start : g.start = startU.val := hstart_eq.symm
      have hg_bytes : g.bytes = wire data.val := hdata_w.symm
      have hg_finish : g.finish = endU.val := by
        unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, hend_eq]
      have hg_more : g.more = f.more := hf_more.symm
      have hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4 := rfl
      have haligned : Aligned g := hqueue.1
      have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := ⟨_, _, _, rfl⟩
      have hq_nab : q_base.abandoned = false := by
        rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
        · exact hab
        · rw [hgath0] at hab; cases hab
      have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
      have hnot_in_rest : ∀ qx, (k, qx) ∉ qrRest := by
        intro qx hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
      have hinv6_rest : ReasmV6Carried (hostOf c e4 e6 g4 g6) live qrRest := reasmV6Carried_filter hinv6 _
      -- Check whether `g` overlaps an existing fragment in `q_base.fragments`:
      let hasOv : Prop := ∃ h0 ∈ q_base.fragments, Overlap g h0
      let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 }
      let r_next : FictionetSpec.Ip.Host.Reassembly :=
        if hasOv then { q_base with abandoned := true } else r_new
      let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_next)] }
      have hstep1_r :
          ((∀ r0, (k, r0) ∉ q.reasm) ∧
            r_next = { first := t, fragments := [g], last := if g.more then none else some g.finish,
                       zero := z0, abandoned := false }) ∨
          ∃ r0, (k, r0) ∈ q.reasm ∧ t < r0.first + timeout (hostOf c e4 e6 g4 g6) k ∧
            let bad := r0.abandoned = true ∨ ∃ h0 ∈ r0.fragments, Overlap g h0 ∧ (ipChoices.dropDuplicates6 = true ∨ ¬ SameFragment g h0)
            (bad ∧ r_next = { r0 with abandoned := true }) ∨
            (¬ bad ∧ r_next = { r0 with fragments := r0.fragments ++ [g],
                                        last := if g.more then r0.last else some g.finish,
                                        zero := match r0.zero with | some z' => some z' | none => z0 }) := by
        rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · have hm0' : (k, q_base) ∈ q.reasm := by rwa [hkey_eq] at hmem0
          have hme' : (k, q_ex) ∈ q.reasm := by rwa [hkey_eq] at hmem_ex
          have hq_eq : q_base = q_ex := pairwise_unique_val hinv.reasm.pairwise hm0' hme'
          subst hq_eq
          right; refine ⟨q_base, hm0', ?_, ?_⟩
          · have hfr := hkey_fresh q_base (by rw [hkey_eq]; exact hm0')
            rw [hkey_eq, heff_val] at hfr; exact hfr
          by_cases hov : hasOv
          · left; refine ⟨Or.inr ?_, by simp only [r_next, hov, ↓reduceIte]⟩
            obtain ⟨h0, hh0, hov0⟩ := hov; exact ⟨h0, hh0, hov0, Or.inl rfl⟩
          · right; refine ⟨?_, by simp only [r_next, hov, ↓reduceIte, r_new, g, z0]⟩
            rintro (hab | ⟨h0, hh0, hov0, _⟩)
            · rw [hq_nab] at hab; cases hab
            · exact hov ⟨h0, hh0, hov0⟩
        · have hq_eq : q_base = { first := eff.val, fragments := [], last := none, zero := none, abandoned := false } := by
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact absurd hm (hnot_in q_base)
            · exact (Prod.mk.inj hpair).2
          subst hq_eq
          have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
          left; exact ⟨fun r_x hm => hnot_in r_x (by rwa [hkey_eq]),
            by simp only [r_next, hno_ov, ↓reduceIte, r_new, g, z0, heff_val, List.nil_append]⟩
      have hstep1 : (¬ ∃ n z', Finished r_next n z') →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) q1 :=
        fun hunf_new => ⟨hinv.heldNone, hwf6, haddr, hwf_frag, hqueue, r_next, hstep1_r, Or.inl ⟨hunf_new, rfl⟩⟩
      have hstep1_held : (∃ n z', Finished r_next n z') →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) { q1 with held := some k } :=
        fun hfin => ⟨hinv.heldNone, hwf6, haddr, hwf_frag, hqueue, r_next, hstep1_r, Or.inr ⟨hfin, rfl⟩⟩
      have hstep1_drop : ∃ q1x, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) q1x ∧
          ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) q' →
            Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm6 k) q' := by
        by_cases hfin : ∃ n z', Finished r_next n z'
        · refine ⟨{ q1 with held := some k }, hstep1_held hfin, fun q' hs => ?_⟩
          have hq1_held : q1.held = none := hinv.heldNone
          obtain ⟨r_d, hm_d, hk_d, hd_d, hq'_d⟩ := hs
          refine ⟨r_d, hm_d, hk_d, hd_d, ?_⟩
          rw [hq'_d]; simp [hq1_held]
        · exact ⟨q1, hstep1 hfin, fun _ hs => hs⟩
      have hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_append_fresh hpw_rest k r_next hnot_in_rest
      have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
        simp only [q1, List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp hx).2)]
      obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
      have hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest) := by
        intro k0 q0 hkne
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨_, hqr0_eq⟩
        · simp [qrRest, hkne]
        · rw [hqr0_eq, hkey_eq]
          change (k0, q0) ∈ q.reasm ++ [(k, _)] ↔ (k0, q0) ∈ qrRest
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hkne,
            false_and, or_false, qrRest, List.mem_filter, decide_eq_true_eq, and_iff_left hkne]
      have hhold_ne0 : r0.holding.val ≠ atIdx.val := by
        intro heq; have hh := (hheld0 atIdx.val hat_lt0).mpr heq.symm; rw [hgath0] at hh; cases hh
      have hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := by
        intro z hz
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).1 z hz
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hz; cases hz
      have hqbase_live : live → ∀ z, q_base.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z := by
        intro input z hz
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.2 input k q_base (by rwa [hkey_eq] at hmem0) hk_v6).1 z hz
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hz; cases hz
      have hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish := by
        intro f hf
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).2.1 f hf
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hf; cases hf
      have hqbase_key : ∀ z, q_base.zero = some z → ∀ source destination ident,
          k = Key.v6 source destination ident → destination6 z.header = destination := by
        intro z stored source destination ident keyed
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).2.2 z stored source destination ident keyed
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at stored
            cases stored
      have hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
          k = Key.v6 source destination ident → destination6 z.header = destination := by
        intro z stored source destination ident keyed
        have packetKey : Key.v6 (source6 (wire p.val)) (destination6 (wire p.val))
            (fragId (wire p.val) at_f.val) = Key.v6 source destination ident := keyed
        have destinationEq := (Key.v6.inj packetKey).2.1
        have storedUpdate : (match q_base.zero with
            | some prior => some prior
            | none => zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
                at_f.val h.field.val (cast != .Unicast) g) = some z := stored
        exact zeroIf6_destination_frame (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
          at_f.val h.field.val (cast != .Unicast) g q_base.zero destination h40_atf
          (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos destinationEq
          (fun prior old => hqbase_key prior old source destination ident keyed) z storedUpdate
      have hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish := by
        intro f hf
        simp only [r_new, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hqbase_pos f hf
        · rw [hg_start, hg_finish, hend_eq]; omega
      let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with now := eff }
      have hinv_free_drop : ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
          ReasmWfExc mem r_x atIdx.val → r_x.count = r0.count → r_x.data_max = r0.data_max →
          r_x.holding = r0.holding →
          (∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
            bsx.length = bs0.length ∧
            ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]?) →
          (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
            ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
              ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) →
          ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
            IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
        intro r_x hwfx hcntx hdmx hholdx hbsrel hssx_eq
        obtain ⟨ssx, bsx, hssx, hbsx, hcntx_le, hblenx, hswfsx, hheldx, huniqx⟩ := hwfx.memSlices
        obtain ⟨hbsx_len, hbsx_ot⟩ := hbsrel bsx hbsx
        obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
        have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
            mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
            mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
            ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
              r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
              (∀ (i : Nat) (hi : i < r_x.count.val),
                SlotWfExc atIdx.val r_x.data_max.val bs1 i
                  (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
              (∀ (i : Nat) (hi : i < r_x.count.val), i ≠ atIdx.val →
                ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = r_x.holding.val)) ∧
              (∀ (i j : Nat) (hi : i < r_x.count.val) (hj : j < r_x.count.val),
                i ≠ j →
                (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
                (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
                (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
                  (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
              (∀ (i : Nat), i < r_x.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
                (ss1.val[i]'hilen).phase.isActive = true →
                  ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                    SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen)
                      (keyOf (ss1.val[i]'hilen).key) q0) ∧
              (∀ k0 q0, (k0, q0) ∈ qrRest →
                ∃ (i : Nat), i < r_x.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
                  (ss1.val[i]'hilen).phase.isActive = true ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
          refine ⟨ssx, bsx, hssx, hbsx, hcntx_le, hblenx, hswfsx, fun i hi _ => hheldx i hi, huniqx, ?_, ?_⟩
          · intro i hi hilen hne hact
            have hi0 : i < r0.count.val := by rw [← hcntx]; exact hi
            have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hssx_len; omega
            rw [hssx_ne i hilen hne] at hact ⊢
            obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi0 hilen0 hact
            have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
              intro heq
              have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
              exact huniq0 i atIdx.val hi0 hat_lt0 hne hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen0
            exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by
              rw [hdmx]; exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0⟩
          · intro k0 q0 hm0
            have hkne : k0 ≠ k := of_decide_eq_true (List.mem_filter.mp hm0).2
            obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
            have hne : i ≠ atIdx.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
            have hilenx : i < ssx.val.length := by simp only [Slice.length] at hssx_len; omega
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨i, by rw [hcntx]; exact hi, hilenx, hne, by rw [hssx_ne i hilenx hne]; exact hact, ?_⟩
            rw [hssx_ne i hilenx hne, hdmx]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0
        obtain ⟨r_f, hfree, hrinv_f, hcf, hdf, hhf⟩ :=
          reasm_free_other_exc_spec mem (hostOf c e4 e6 g4 g6) r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
            hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0)
            hpw_rest hslices
        have hinv_eff := ipInv_with_now hinv eff heff_ge
        refine ⟨r_f, hfree,
          { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
            pmax := hinv_eff.pmax, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
            groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
            last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
            reasm := hrinv_f,
            reasmV4Ok := fun k0 r0 hm0 hv40 => hinv_eff.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
            owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
            owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
            limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
            sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
            holdNone := by
              show r_f.holding = r_f.count
              rw [hhf, hcf, hholdx, hcntx, hhold0, hcnt0]; exact hinv.holdNone,
            defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
            frozen := hinv_eff.frozen_of rfl rfl (hcf.trans (hcntx.trans hcnt0)) rfl (hdf.trans (hdmx.trans hdm0)),
            sound := fun k0 r0 hm0 => hinv_eff.sound k0 r0 (List.mem_filter.mp hm0).1,
            v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1 }⟩
      -- Helper: build `ReasmInv` for `q1.reasm` when `r_cur` updates slot `atIdx` (keeping phase active + same deadline)
      -- and leaves other slots' memory untouched:
      have hmk_rinv : ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
          (ssc : Slice reasm.Slot) (bsc : Slice U8),
          ReasmWf mem r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max →
          r_cur.earliest = r0.earliest →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
          ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
          (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega)) →
          (∀ (h : atIdx.val < ssc.val.length),
            (ssc.val[atIdx.val]'h).phase.isActive = true ∧
            (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
            (ssc.val[atIdx.val]'h).key = key ∧
            SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_next) →
          (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) →
          ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm := by
        intro r_cur ssc bsc hwfc hcntc hdmc hearlc hssc hbsc hsscl hbscl hss_ne hat_p hbs_ot
        have hvlc : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
        obtain ⟨hact_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc
        refine { wf := hwfc, pairwise := hqr1_pw, matchSlices := fun ss' bs' hss' hbs' => ?_ }
        rw [hssc, Result.ok.injEq] at hss'; subst hss'
        rw [hbsc, Result.ok.injEq] at hbs'; subst hbs'
        have htake_eq : ssc.val.take r0.count.val = (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvlc) := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_set]; simp only [Slice.length] at hsscl; omega
          · intro i hi1 hi2
            rw [List.getElem_take]
            by_cases hieq : i = atIdx.val
            · subst hieq; rw [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hieq), List.getElem_take, hss_ne i _ hieq]
        have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
          rw [hearlc, hcntc, hearl0, htake_eq]
          symm
          apply minWake_set_same_wake _ atIdx.val (ssc.val[atIdx.val]'hvlc)
            (by rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega)
          rw [List.getElem_take]; unfold slotWakeOpt
          cases hp : (ssc.val[atIdx.val]'hvlc).phase <;> rw [hp] at hact_c <;> simp [hgath0, hdl_c, reasm.Phase.isActive] at hact_c ⊢
        refine ⟨hearl_eq, ?_, ?_⟩
        · intro i hi hilen hact
          rw [hcntc] at hi
          by_cases hieq : i = atIdx.val
          · subst hieq
            exact ⟨r_next, by rw [hkey_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self,
              by rw [hdmc, hkey_c, hkey_eq]; exact hmatch_c⟩
          · have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
            rw [hss_ne i hilen hieq] at hact ⊢
            obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hilen0 hact
            have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
              intro heq
              have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
              exact huniq0 i atIdx.val hi hat_lt0 hieq hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
            rw [hdmc]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hieq) hmt0
        · intro k0 q0 hm0
          simp only [q1, List.mem_append, List.mem_singleton] at hm0
          rcases hm0 with hm_r | hpair
          · have hkne : k0 ≠ k := of_decide_eq_true (List.mem_filter.mp hm_r).2
            obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
            have hine : i ≠ atIdx.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
            have hilenc : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨i, by rw [hcntc]; exact hi, hilenc, by rw [hss_ne i hilenc hine]; exact hact, ?_⟩
            rw [hss_ne i hilenc hine, hdmc]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hine) hmt0
          · rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
            exact ⟨atIdx.val, by rw [hcntc]; exact hat_lt0, hvlc, hact_c, by rw [hdmc]; exact hmatch_c⟩
      have hgather_prefix : v6.gather mem s_o now cast p h at_f = (do
          let (p1, r1) ← reasm.Reassembly.place mem r0 atIdx startU data reasm.Overlaps.Refused
          let b3 ← match p1 with | .In => ok false | .Overlap => ok true
          if b3 then
            let r4 ← reasm.Reassembly.abandon mem r1 atIdx
            ok (.Done, { host := host_eff, reasm := r4 })
          else
            let (b1, r2) ← reasm.Reassembly.ends mem r1 atIdx endU f.more
            if b1 then
              let i6 ← fictionet_proto_ip.ipv6.ecn p
              let (b2, r3) ← reasm.Reassembly.mark_ecn mem r2 atIdx i6
              if b2 then
                if startU = 0#usize then
                  let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
                  let s1 ← Slice.index_usize s_sl atIdx
                  if s1.head = 0#usize then
                    let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
                    let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
                    let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
                    let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
                    let i7 := Slice.len data
                    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut slot.zero_quote)
                    let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := i1 }
                    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
                    let a := to_slice_mut_back s6
                    let s7 := index_mut_back { slot with zero := i7, cast := cast, next := f.next_header, field := h.field, zero_quote := a }
                    let t_sl := as_mut_back s7
                    let b4 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
                    if b4 then v6.reassembled mem { host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                    else ok (.Done, { host := host_eff, reasm := { r4 with slots := t_sl } })
                  else
                    let b4 ← reasm.Reassembly.complete mem r3 atIdx
                    if b4 then v6.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                    else ok (.Done, { host := host_eff, reasm := r3 })
                else
                  let b4 ← reasm.Reassembly.complete mem r3 atIdx
                  if b4 then v6.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                  else ok (.Done, { host := host_eff, reasm := r3 })
              else
                let r4 ← reasm.Reassembly.free mem r3 atIdx
                ok (.Done, { host := host_eff, reasm := r4 })
            else
              let r3 ← reasm.Reassembly.free mem r2 atIdx
              ok (.Done, { host := host_eff, reasm := r3 })) := by
        unfold v6.gather
        refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        refine v6_step_bind heff_ok (v6_step_bind hend_op (v6_step_bind hexp_op (v6_step_bind hslot_for ?_)))
        change (if atIdx = r0.count then _ else _) = _; simp only [hat_eq, ↓reduceIte]; rfl
      -- Step 1: `place` with `Overlaps.Refused`; an overlap abandons the packet before the end and ECN checks
      have hgath_fn0 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
          ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering := by
        intro ss hss h0; rw [hss0, Result.ok.injEq] at hss; subst hss; exact hgath0
      obtain ⟨htot0, hreach0, hfrags0, hblks0, hdat0, hecn0, hecn9_0, hhd0_0, hzero0⟩ := hmatch0.gathering hgath0
      obtain ⟨placed, r1, hplace, hwf1x, hcnt1, hdm1, hhold1, hearl1, hempty1, hpos1⟩ :=
        reasm_place_exc_spec mem r0 atIdx startU data .Refused hrinv0.wf hat_lt0
          (by rw [hdm0]; exact hfit_dm) hgath_fn0
      obtain ⟨ss1, bs3, hss1, hbs1p, hcnt1_le, hblen1, hswfs1, hheld1, huniq1⟩ := hwf1x.memSlices
      obtain ⟨hov_iff, hov_eq, hin_p⟩ := hpos1 hdl_pos ss0 bs0 ss1 bs3 hss0 hbs0 hss1 hbs1p
      -- Exact equivalence `placed = .Overlap ↔ hasOv`
      have hpl_iff_ov : placed = .Overlap ↔ hasOv := by
        rw [hov_iff]
        constructor
        · rintro ⟨_, b, hb_lo, hb_hi, hb_one⟩
          have hb_dm : b < r0.data_max.val / 8 := by
            have hce : ceilDiv8 (startU.val + data.length) ≤ r0.data_max.val / 8 := by
              unfold ceilDiv8; have := hrinv0.wf.dataMaxAligned; rw [← hdm0] at hfit_dm; omega
            omega
          obtain ⟨h0, hh0, hh_pos, hh_lo, hh_hi⟩ := (hblks0 b hb_dm).mp hb_one
          have hh_s8 := (hfrags0 h0 hh0).2.1
          have hg_s8 : g.start % 8 = 0 := by rw [hg_start, hstart_eq]; omega
          have h8b_g : 8 * b < g.finish := by rw [hg_finish, hend_eq]; unfold ceilDiv8 at hb_hi; omega
          have h8b_h : 8 * b < h0.finish := by unfold ceilDiv8 at hh_hi; omega
          exact ⟨h0, hh0, Or.inl ⟨by rw [hg_start, hg_finish, hend_eq]; omega, hh_pos, by rw [hg_start]; omega, by omega⟩⟩
        · rintro ⟨h0, hh0, hov0⟩
          have hh_pos : h0.start < h0.finish := hqbase_pos h0 hh0
          have hg_pos : g.start < g.finish := by rw [hg_start, hg_finish, hend_eq]; omega
          have hgl_hh : g.start < h0.finish ∧ h0.start < g.finish := by
            rcases hov0 with ⟨_, _, h1, h2⟩ | ⟨h0', _, _⟩ | ⟨h0', _, _⟩
            · exact ⟨h1, h2⟩
            · omega
            · omega
          let pos := max g.start h0.start
          have hgl : g.start ≤ pos := Nat.le_max_left _ _
          have hhl : h0.start ≤ pos := Nat.le_max_right _ _
          have hgh : pos < g.finish := by dsimp only [pos]; omega
          have hhh : pos < h0.finish := by dsimp only [pos]; omega
          refine ⟨rfl, pos / 8, by rw [← hg_start]; omega, by rw [← hend_eq, ← hg_finish]; unfold ceilDiv8; omega, ?_⟩
          have hb_dm : pos / 8 < r0.data_max.val / 8 := by
            have := (hfrags0 h0 hh0).2.2.1; have := hrinv0.wf.dataMaxAligned; omega
          exact (hblks0 (pos / 8) hb_dm).mpr ⟨h0, hh0, hh_pos, by omega, by unfold ceilDiv8; omega⟩
      cases hpl : placed with
      | Overlap =>
        have hov : hasOv := hpl_iff_ov.mp hpl
        have hr1_eq : r1 = r0 := hov_eq hpl
        have hsound_next : IpLayerRuns.Sound r_next := by
          simp only [r_next, hov, ↓reduceIte]
          rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
          · exact hinv.sound k q_base (by rwa [hkey_eq] at hmem0)
          · exfalso
            obtain ⟨h0, hh0, _⟩ := hov
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact hnot_in q_base hm
            · rw [(Prod.mk.inj hpair).2] at hh0; cases hh0
        have hnfin_next : ¬ ∃ n z', Finished r_next n z' := by
          simp only [r_next, hov, ↓reduceIte]
          rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
          · intro ⟨n, z', hfin⟩
            exact hunfq (k, q_base) (by rwa [hkey_eq] at hmem0) ⟨n, z', hfin⟩
          · exfalso
            obtain ⟨h0, hh0, _⟩ := hov
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact hnot_in q_base hm
            · rw [(Prod.mk.inj hpair).2] at hh0; cases hh0
        have hact0 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase.isActive = true := by
          intro ssx hssx h0; rw [hgath_fn0 ssx hssx h0]; rfl
        obtain ⟨r4, hab, hwf4, hcnt4, hdm4, hhold4, hearl4, hmem4, hss4_rel⟩ :=
          reasm_abandon_wf_spec mem r0 atIdx hrinv0.wf hat_lt0 hact0
        obtain ⟨ss4, bs4, hss4, hbs4, _⟩ := hwf4.memSlices
        have hbs4_eq : bs4 = bs0 := by rw [hmem4, hbs0, Result.ok.injEq] at hbs4; exact hbs4.symm
        subst bs4
        obtain ⟨hss4_len, hss4_at⟩ := hss4_rel ss0 ss4 hss0 hss4
        have hss4_set := hss4_at hvl0
        have hvl4 : atIdx.val < ss4.val.length := by simp only [Slice.length] at hss4_len; omega
        have hsl4_eq : ss4.val[atIdx.val]'hvl4 =
            { ss0.val[atIdx.val]'hvl0 with phase := .Abandoned } := by
          simp only [hss4_set, List.getElem_set_self]
        have hmatch4 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss4.val[atIdx.val]'hvl4) k r_next := by
          rw [hsl4_eq]; simp only [r_next, hov, ↓reduceIte]
          exact
            { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
              keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
              phaseMatch := Or.inr ⟨rfl, rfl⟩
              deadlineEq := hmatch0.deadlineEq
              firstEq := hmatch0.firstEq
              timeoutEq := hmatch0.timeoutEq
              lastWitness := fun hc => by cases hc
              gathering := fun hc => by cases hc }
        have hrinv4 : ReasmInv mem (hostOf c e4 e6 g4 g6) r4 q1.reasm :=
          hmk_rinv r4 ss4 bs0 hwf4 hcnt4 hdm4 hearl4 hss4 hbs4 hss4_len rfl
            (fun i hi hne => by simp only [hss4_set, List.getElem_set_ne (Ne.symm hne)])
            (fun h => ⟨by rw [hsl4_eq]; rfl, by rw [hsl4_eq], by rw [hsl4_eq]; exact hkey0, hmatch4⟩)
            (fun _ _ _ _ _ => rfl)
        have hinv_eff := ipInv_with_now hinv eff heff_ge
        have hinv4 : IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r4 } q1 :=
          { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
            pmax := hinv_eff.pmax, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
            groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
            last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
            reasm := hrinv4,
            reasmV4Ok := by
              intro k0 r0' hm0 hv40
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
              · exfalso; have hk0_eq := (Prod.mk.inj hpair).1
                obtain ⟨_, _, _, _, hk4⟩ := hv40; rw [hk0_eq] at hk4; dsimp only [k] at hk4; cases hk4
            owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
            owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
            limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
            sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
            holdNone := ((hhold4.trans hhold0).trans hinv.holdNone).trans (hcnt4.trans hcnt0).symm,
            defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
            frozen := hinv_eff.frozen_of rfl rfl (hcnt4.trans hcnt0) rfl (hdm4.trans hdm0),
            sound := by
              intro k0 r0 hm0
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
              · rw [(Prod.mk.inj hpair).2]; exact hsound_next
            v4Live := by
              intro s0 d0 p0 i0 r0 hm0
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
              · exfalso; have hk0_eq := (Prod.mk.inj hpair).1; dsimp only [k] at hk0_eq; cases hk0_eq }
        have hinv6_4 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm :=
          reasmV6Carried_append_v6 hinv6_rest
            (fun z hz => by simp only [r_next, hov, ↓reduceIte] at hz; exact hqbase_zok z hz)
            (fun input z hz => by simp only [r_next, hov, ↓reduceIte] at hz; exact hqbase_live input z hz)
            (fun f hf => by simp only [r_next, hov, ↓reduceIte] at hf; exact hqbase_pos f hf)
            (fun z stored source destination ident keyed => by
              simp only [r_next, hov, ↓reduceIte] at stored
              exact hqbase_key z stored source destination ident keyed)
        have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r4 }) := by
          rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl, hr1_eq]
          refine v6_step_bind rfl ?_; simp only [↓reduceIte]
          exact v6_step_bind hab rfl
        exact fin ⟨.Done, { host := host_eff, reasm := r4 }, hrun,
          Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, q1, hstep1 hnfin_next,
            Or.inl ⟨hinv4, hinv6_4, rfl⟩⟩)⟩
      | In =>
        have hnov : ¬ hasOv := fun hov => by have := hpl_iff_ov.mpr hov; rw [hpl] at this; cases this
        have hrnext_eq : r_next = r_new := by simp only [r_next, hnov, ↓reduceIte]
        obtain ⟨hss1l, hbs1l, hss1_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ := hin_p hpl
        obtain ⟨newReach, hnr_val0, hss1_set0⟩ := hss1_s hvl0
        have hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val := by
          rw [hnr_val0, hend_eq]
        have hss1_set : ss1.val = ss0.val.set atIdx.val
            { ss0.val[atIdx.val]'hvl0 with reach := newReach } := hss1_set0
        have hvl1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hss1l; omega
        have hsl1_eq : ss1.val[atIdx.val]'hvl1 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } := by
          simp only [hss1_set, List.getElem_set_self]
        have hbs3_len : bs3.length = bs0.length := hbs1l
        have hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
            bs3.val[pos]? = bs0.val[pos]? := hbs3_hd0
        have hbs3_dt : ∀ pos < r0.data_max.val,
            bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
              if startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
              else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
          simpa [hend_eq] using hbs3_dt0 pos hpos
        have hbs3_bk : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
              if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
              else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := fun b hb => by
          have := hbs3_bk0 b hb
          simpa [hend_eq, show startU.val < startU.val + data.length by omega] using this
        have hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]? := hbs3_ot0
        have hbsrel1 : ∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bsx →
            bsx.length = bs0.length ∧
            ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]? := by
          intro bsx hbsx; rw [hbs1p, Result.ok.injEq] at hbsx; subst hbsx; exact ⟨hbs3_len, hbs3_ot⟩
        by_cases hE : (ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨
            endU.val ≤ (ss0.val[atIdx.val]'hvl0).total.val
        · -- the end the fragment implies is not below the known end: `ends` runs on a well-formed state
          have hwf1 : ReasmWf mem r1 := by
            refine hwf1x.toWf ?_
            intro ssx hssx hl
            rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [hdm1, show ss1.val[atIdx.val]'hl = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]
            exact slotTotalOk_reach (hswfs0 atIdx.val hat_lt0).totalBound hnr_val hE
          have hgath1 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
              ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := by
            intro ssx hssx h0; rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]
            exact hgath0
          -- Step 2: `ends`
          obtain ⟨b1, r2, hends, hwf2, hcnt2, hdm2, hhold2, hearl2, hmem2, hss2_rel⟩ :=
            reasm_ends_spec mem r1 atIdx endU f.more hwf1 (by rw [hcnt1]; exact hat_lt0)
              (by rw [hdm1, hdm0, hend_eq]; exact hfit_dm) hgath1
          obtain ⟨ss2, bs2, hss2, hbs2, _⟩ := hwf2.memSlices
          have hbs2_eq : bs2 = bs3 := by rw [hmem2, hbs1p, Result.ok.injEq] at hbs2; exact hbs2.symm
          subst bs2
          obtain ⟨hss2_len, hss2_at⟩ := hss2_rel ss1 ss2 hss1 hss2
          obtain ⟨hm1_iff, hm0_iff⟩ := hss2_at hvl1
          rw [hsl1_eq] at hm1_iff hm0_iff
          dsimp only at hm1_iff hm0_iff
          cases b1 with
          | false =>
            have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
                ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                  ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
              intro ssx hssx; rw [hss2, Result.ok.injEq] at hssx; subst hssx
              have hv : ss2.val = ss1.val := by
                cases hm : f.more with
                | true => exact (hm1_iff hm).2
                | false => exact (hm0_iff hm).2.1 rfl
              exact ⟨hss2_len.trans hss1l, fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
            obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 (hwf2.toExc _) (hcnt2.trans hcnt1) (hdm2.trans hdm1)
              (hhold2.trans hhold1)
              (fun bsx hbsx => hbsrel1 bsx (by rw [hmem2] at hbsx; exact hbsx)) hss2_eq_all
            have hincons : ∃ f ∈ r_new.fragments, f.more = false ∧ ∃ g' ∈ r_new.fragments, f.finish < g'.finish := by
              cases hm : f.more with
              | true =>
                have hcond := (hm1_iff hm).1
                simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
                obtain ⟨htne, hlt_end⟩ := hcond
                exfalso
                rcases hE with hu | hle
                · exact htne hu
                · omega
              | false =>
                have hcond := (hm0_iff hm).1
                simp only [Bool.false_eq_true, false_iff] at hcond
                by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
                · rw [hreach0] at hreach_lt; unfold Reassembly.reach at hreach_lt
                  obtain ⟨f_old, hf_mem, hf_gt⟩ := reach_gt_exists q_base.fragments endU.val hreach_lt
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_more]; exact hm,
                    f_old, List.mem_append_left _ hf_mem, by rw [hg_finish]; exact hf_gt⟩
                · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨
                      (ss0.val[atIdx.val]'hvl0).total = endU) :=
                    fun hc => hcond ⟨hc, by show newReach.val ≤ endU.val; rw [hnr_val]; omega⟩
                  push Not at hnot_tot
                  have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
                    rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu hnot_tot.1; exact hl
                  obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
                  have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val := fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
                  by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
                  · exact ⟨f_old, List.mem_append_left _ hf_mem, hf_m0, g, List.mem_append_right _ List.mem_cons_self,
                      by rw [hf_fin, hg_finish]; exact hlt_t⟩
                  · exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_more]; exact hm,
                      f_old, List.mem_append_left _ hf_mem, by rw [hg_finish, hf_fin]; omega⟩
            have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
              refine ⟨r_next, List.mem_append_right _ List.mem_cons_self, hk_v6, ?_, by simp only [q1, hqr1_filter, hinv.heldNone]; simp⟩
              rw [hrnext_eq]; exact Or.inr (Or.inr hincons)
            obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
            have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r3 }) := by
              rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
              refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
              refine v6_step_bind hends ?_; change (if false = true then _ else _) = _
              simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl
            exact fin ⟨.Done, { host := host_eff, reasm := r3 }, hrun,
              Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, q1x, hstep1x,
                Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest }, hlift _ hdrop_ev, rfl, rfl, rfl, rfl, Or.inl rfl,
                  hinv3, hinv6_rest, rfl⟩⟩)⟩
          | true =>
            have hss2_val_set : ∃ newTot : Usize,
                ss2.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } ∧
                ((newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val)) ∧
                (newTot = reasm.UNKNOWN ∨ endU.val ≤ newTot.val) := by
              cases hm : f.more with
              | true =>
                obtain ⟨hcond, hsame⟩ := hm1_iff hm
                exact ⟨(ss0.val[atIdx.val]'hvl0).total, by rw [hsame, hss1_set],
                  by simp only [r_new, hg_more, hm, ↓reduceIte]; exact htot0, hcond.mp rfl⟩
              | false =>
                obtain ⟨_, _, hset⟩ := hm0_iff hm
                obtain ⟨hset_val, hne_unk⟩ := hset rfl
                exact ⟨endU, by rw [hset_val, hss1_set, List.set_set],
                  Or.inr ⟨hne_unk, by simp only [r_new, hg_more, hm, Bool.false_eq_true, ↓reduceIte, hg_finish]⟩,
                  Or.inr (le_refl _)⟩
            obtain ⟨newTot, hss2_set, htot1, hend_le_tot1⟩ := hss2_val_set
            have hvl2 : atIdx.val < ss2.val.length := by simp only [Slice.length] at hss2_len; omega
            have hsl2_eq : ss2.val[atIdx.val]'hvl2 =
                { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } := by
              simp only [hss2_set, List.getElem_set_self]
            -- Step 3: `ipv6.ecn` + `mark_ecn`
            obtain ⟨ecnU, hecn_op, hecnU_val, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read p (by omega))
            have hecnU_eq : ecnU.val = byteAt (wire p.val) 1 / 16 % 4 := by
              rw [hecnU_val]; unfold ecnField; simp [wire]
            obtain ⟨b2, r3, hmark, hwf3, hcnt3, hdm3, hhold3, hearl3, hmem3, hss3_rel⟩ :=
              reasm_mark_ecn_spec mem r2 atIdx ecnU hwf2 (by rw [hcnt2, hcnt1]; exact hat_lt0)
            obtain ⟨ss3, bs3', hss3, hbs3', _⟩ := hwf3.memSlices
            have hbs3_eq' : bs3' = bs3 := by rw [hmem3, hmem2, hbs1p, Result.ok.injEq] at hbs3'; exact hbs3'.symm
            subst bs3'
            have hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3 := by
              rw [hmem3, hmem2, hbs1p]
            obtain ⟨hss3_len0, hss3_at⟩ := hss3_rel ss2 ss3 hss2 hss3
            obtain ⟨ecn', hecn'_val, hss3_set0, hb2_iff⟩ := hss3_at hvl2
            have hss3_len : ss3.length = ss0.length := hss3_len0.trans (hss2_len.trans hss1l)
            have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
            have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
                { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              simp only [hss3_set0, List.getElem_set_self, hsl2_eq]
            have hss3_set : ss3.val = ss0.val.set atIdx.val
                { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              rw [hss3_set0, hsl2_eq, hss2_set, List.set_set]
            have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
              rw [hecn'_val, hsl2_eq]; dsimp only
              rw [hecn0, hecnU_eq, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
              simp only [r_new, List.map_append, List.map_singleton, foldl_or_append_singleton, hg_ecn]
            cases b2 with
            | false =>
              have hss3_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
                  ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                    ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
                intro ssx hssx; rw [hss3, Result.ok.injEq] at hssx; subst hssx
                exact ⟨hss3_len, fun i hi hne => by
                  simp only [hss3_set0, hss2_set, List.getElem_set_ne (Ne.symm hne)]⟩
              obtain ⟨r4, hfree4, hinv4⟩ := hinv_free_drop r3 (hwf3.toExc _)
                (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hhold3.trans (hhold2.trans hhold1))
                (fun bsx hbsx => hbsrel1 bsx (by rw [hmem3, hmem2] at hbsx; exact hbsx)) hss3_eq_all
              have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
                refine ⟨r_next, List.mem_append_right _ List.mem_cons_self, hk_v6, ?_, by simp only [q1, hqr1_filter, hinv.heldNone]; simp⟩
                rw [hrnext_eq]
                have hmix : 0 ∈ r_new.fragments.map Fragment.ecn ∧ 3 ∈ r_new.fragments.map Fragment.ecn := by
                  have h9 : ecn'.val &&& 9 = 9 := by by_contra hne; exact absurd (hb2_iff.mpr hne) (by decide)
                  have ⟨hb0, hb3⟩ : ecn'.val.testBit 0 = true ∧ ecn'.val.testBit 3 = true := by
                    by_contra hnot; exact (mark_ecn_bit_iff ecn'.val).mpr hnot h9
                  rw [hecn'_fold, testBit_fold] at hb0 hb3
                  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hb0 hb3
                  exact ⟨hb0, hb3⟩
                refine Or.inr (Or.inl ?_)
                rintro ⟨code, _, hce, _⟩; exact (hce hmix.2).1 hmix.1
              obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
              have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r4 }) := by
                rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
                exact v6_step_bind hfree4 rfl
              exact fin ⟨.Done, { host := host_eff, reasm := r4 }, hrun,
                Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, q1x, hstep1x,
                  Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest }, hlift _ hdrop_ev, rfl, rfl, rfl, rfl, Or.inl rfl,
                    hinv4, hinv6_rest, rfl⟩⟩)⟩
            | true =>
              have hecn'_nmix : (ecn'.val &&& 9) ≠ 9 := hb2_iff.mp rfl
              have hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
                  (f.more = false → r_new.last = some f.finish) := by
                intro f0 hf0
                simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                rcases hf0 with hm_o | rfl
                · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := hfrags0 f0 hm_o
                  refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
                  have hlo := hm0 hfm
                  cases hgm : g.more with
                  | true => dsimp only [r_new]; simp [hgm, hlo]
                  | false =>
                    have hm_f : f.more = false := hg_more.symm.trans hgm
                    obtain ⟨hcond0, _, _⟩ := hm0_iff hm_f
                    have hc0 := hcond0.mp rfl
                    rcases htot0 with ⟨_, hno⟩ | ⟨htne, hls⟩
                    · rw [hlo] at hno; cases hno
                    · rw [hlo] at hls
                      rcases hc0.1 with hu | heq_e
                      · exact absurd hu htne
                      · have hf_eq : f0.finish = endU.val := by have := Option.some.inj hls; rw [this, heq_e]
                        dsimp only [r_new]; simp [hgm, hg_finish, hf_eq]
                · refine ⟨haligned, by rw [hg_start, hstart_eq]; omega, by rw [hg_finish, hend_eq, hdm0]; exact hfit_dm,
                    by rw [hg_ecn]; exact Nat.mod_lt _ (by decide), fun hgm => by dsimp only [r_new]; simp [hgm]⟩
              have hreach_new : newReach.val = r_new.reach := by
                rw [hnr_val, hreach0, ← hg_finish]; unfold Reassembly.reach; simp only [r_new, reach_append_singleton]
              have hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n := by
                intro n hn
                cases hgm : g.more with
                | true =>
                  simp only [r_new, hgm, ↓reduceIte] at hn
                  obtain ⟨f0, hf0, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn
                  exact ⟨f0, List.mem_append_left _ hf0, hfm, hff⟩
                | false =>
                  simp only [r_new, hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩
              have hblks_new : ∀ b < r0.data_max.val / 8,
                  bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
                    ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish := by
                intro b hb
                rw [hbs3_bk b hb]
                by_cases hhit : startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val
                · simp only [hhit.1, hhit.2.1, hhit.2.2, and_self, ↓reduceIte, true_iff]
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_start, hg_finish]; exact hhit.1,
                    by rw [hg_start]; exact hhit.2.1, by rw [hg_finish]; exact hhit.2.2⟩
                · simp only [hhit, ↓reduceIte, hblks0 b hb]
                  constructor
                  · rintro ⟨f0, hf0, h1, h2, h3⟩; exact ⟨f0, List.mem_append_left _ hf0, h1, h2, h3⟩
                  · rintro ⟨f0, hf0, h1, h2, h3⟩
                    simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                    rcases hf0 with hmo | rfl
                    · exact ⟨f0, hmo, h1, h2, h3⟩
                    · rw [hg_start] at h1 h2; rw [hg_finish] at h1 h3; exact absurd ⟨h1, h2, h3⟩ hhit
              have hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
                  ∃ f ∈ r_new.fragments, ∃ u : U8,
                    bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
                    f.byteAt pos = some (UInt8.ofBitVec u.bv) := by
                rintro pos ⟨f0, hf0, hlo0, hhi0⟩
                have hpos_lt : pos < r0.data_max.val := by have := (hfrags_new f0 hf0).2.2.1; omega
                rw [hbs3_dt pos hpos_lt]
                by_cases hin : startU.val ≤ pos ∧ pos < endU.val
                · simp only [hin.1, hin.2, and_self, ↓reduceIte]
                  have hidx_d : pos - startU.val < data.val.length := by show pos - startU.val < data.length; omega
                  refine ⟨g, List.mem_append_right _ List.mem_cons_self, data.val[pos - startU.val]'hidx_d,
                    List.getElem?_eq_getElem hidx_d, ?_⟩
                  unfold Fragment.byteAt
                  simp only [hg_start, hin.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map, List.getElem?_eq_getElem hidx_d, Option.map_some]
                · simp only [hin, ↓reduceIte]
                  have hex_old : ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
                    simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                    rcases hf0 with hmo | rfl
                    · exact ⟨f0, hmo, hlo0, hhi0⟩
                    · rw [hg_start] at hlo0; rw [hg_finish] at hhi0; exact absurd ⟨hlo0, hhi0⟩ hin
                  obtain ⟨f', hf', u, hu, hfb⟩ := hdat0 pos hex_old
                  exact ⟨f', List.mem_append_left _ hf', u, hu, hfb⟩
              by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
              · obtain ⟨hstart0, hhd0_u⟩ := hfirst0
                have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
                have hfo0 : fragOffset (wire p.val) at_f.val = 0 := by
                  have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega
                obtain ⟨hfm_t, hinv_insp, hinv_fext, hinv_shift⟩ := hzero_props hfo0
                have hqbase_znone : q_base.zero = none := hhd0_0.mp (by rw [hhd0_u]; rfl)
                have hrnew_z : r_new.zero = some (zero6of (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast)) := by
                  simp only [r_new, hqbase_znone, z0, zeroIf6, hg_start0, ↓reduceIte]
                have hbs3_dt0_0 : ∀ pos < r0.data_max.val,
                    bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
                      if pos < data.length then data.val[pos]?
                      else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
                  have := hbs3_dt pos hpos; rw [hstart0] at this; simp [hend_eq, hstart0] at this; exact this
                obtain ⟨r5, ss5, bs4, hstep_z, hwf5, hcnt5, hdm5, hearl5, hhold5, hss5_ref, hbs4, hss5_len, hbs4_len, hss5_ne, hat5, hbs4_ot, hmatch5, hzok5, zeroDestination5⟩ :=
                  v6_gather_keep_zero_spec mem c e4 e6 g4 g6 cast p h at_f i1 f h40_atf hatf_128 hi1_val hatf8_le hend_le
                    hlim_eq hfld_pos hv6 haddr hf_next hfm_t hinv_insp hinv_fext hinv_shift
                    data hdata_val hdata_len atIdx r0 r3 (by rw [hdm0, hdmx]; exact hdl_le_dm)
                    key rfl hcanon k hkey_eq r_new hrnew_z
                    g hg_start0 (by rw [hg_finish, hend_eq, hstart0]; simp) (by rw [hg_more, hf_more]; exact hfm_t)
                    hg_ecn (List.mem_append_right _ List.mem_cons_self)
                    ss0 bs0 ss3 bs3
                    hrinv0.wf.dataMaxAligned hss0 hbs0 hvl0 hgath0 hkey0 hhd0_u hwf3
                    (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
                    (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hearl3.trans (hearl2.trans hearl1))
                    (hhold3.trans (hhold2.trans hhold1))
                    hss3 hbs3 hss3_len hbs3_len
                    newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp) hss3_set hbs3_dt0_0 hbs3_ot
                    htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix hq_nab hmatch0.deadlineEq
                    hmatch0.firstEq hmatch0.timeoutEq
                have zeroKeyDestination5 : ∀ z, r_new.zero = some z → ∀ source destination ident,
                    k = Key.v6 source destination ident → destination6 z.header = destination := by
                  intro z stored source destination ident keyed
                  have packetKey : Key.v6 (source6 (wire p.val)) (destination6 (wire p.val))
                      (fragId (wire p.val) at_f.val) = Key.v6 source destination ident := keyed
                  have destinationEq := (Key.v6.inj packetKey).2.1
                  exact (zeroDestination5 z stored).trans destinationEq
                have hzok5_current : ∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z := by
                  intro z stored
                  have zeroOk := hzok5 z stored
                  refine { zeroOk with headerAddr := ?_ }
                  exact addressed6_of_current_destination c e4 e6 g4 g6 hinv.cfgOk
                    (hostOf c e4 e6 g4 g6) z.header (wire p.val) zeroOk.head40 zeroOk.headerAddr haddr
                    (zeroKeyDestination5 z stored _ _ _ rfl)
                have hrinv5 : ReasmInv mem (hostOf c e4 e6 g4 g6) r5 q1.reasm :=
                  hmk_rinv r5 ss5 bs4 hwf5 hcnt5 hdm5 hearl5 hss5_ref hbs4 hss5_len hbs4_len (hss5_ne hss5_len)
                    (fun h => ⟨by rw [(hat5 h).1]; rfl, (hat5 h).2.1, (hat5 h).2.2, by rw [hrnext_eq]; exact hmatch5 h⟩) hbs4_ot
                obtain ⟨a', s', hfin_op, hcore', hres'⟩ :=
                  v6_gather_finish_spec mem c e4 e6 g4 g6 s q hinv live hinv6 eff t heff_val heff_ge key rfl k hk_v6 r_new
                    (fun z stored => (hzok5_current z stored).toV6ZeroStored)
                    (fun _ => hzok5_current) (fun z stored => (hzok5_current z stored).headerAddr)
                    hpos_new zeroKeyDestination5
                    atIdx r5 (by rw [hcnt5]; exact hat_lt0) (hcnt5.trans hcnt0) (hdm5.trans hdm0) (hhold5.trans hhold0) q1
                    (by simp only [q1, hrnext_eq, qrRest]) hrinv5
                    (fun ssc bsc hssc hbsc => by
                      rw [hss5_ref, Result.ok.injEq] at hssc; subst hssc
                      rw [hbs4, Result.ok.injEq] at hbsc; subst hbsc
                      have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
                      exact ⟨hvl5, (hat5 hvl5).1, (hat5 hvl5).2.2, by rw [hdm5]; exact hmatch5 hvl5⟩)
                have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') := by
                  rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                  refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                  simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                  change (if true = true then _ else _) = _; simp only [↓reduceIte, hstart0]
                  exact hstep_z a' s' (fun r_fin => do
                    let b4 ← reasm.Reassembly.complete mem r_fin atIdx
                    if b4 then v6.reassembled mem { host := host_eff, reasm := r_fin } eff atIdx
                    else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_fin } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe))) hfin_op
                have hnow' : s'.host.now.val = t := by rw [hcore'.now_eq]; exact heff_val
                rcases hres' with ⟨rfl, hrest⟩ | ⟨rfl, ⟨hhd, hlive⟩, hs4'⟩
                · rcases hrest with ⟨hinv', hinv6', hunf', hs4'⟩ | ⟨hfin, ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl ⟨rfl, hnow', hcore', q1, hstep1 (by rw [hrnext_eq]; exact hunf'), Or.inl ⟨hinv', hinv6', hs4'⟩⟩)⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl ⟨rfl, hnow', hcore', { q1 with held := some k },
                      hstep1_held (by rw [hrnext_eq]; exact hfin), Or.inr ⟨ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩⟩)⟩
                · have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
                  have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
                    have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
                  have hr_eq : hhd.r = r_next :=
                    pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
                  exact fin ⟨.Held, s', hrun_full, Or.inr (Or.inr ⟨rfl, hnow', hcore', { q1 with held := some k },
                    hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩, ⟨hhd, hlive⟩, hs4'⟩)⟩
              · -- Not first offset-zero fragment: `r_new.zero = q_base.zero`!
                have hrnew_z : r_new.zero = q_base.zero := by
                  cases hz_o : q_base.zero with
                  | some z' => simp [r_new, hz_o]
                  | none =>
                    have hhd0_eq : (ss0.val[atIdx.val]'hvl0).head = 0#usize := UScalar.eq_of_val_eq (by rw [hhd0_0.mpr hz_o]; rfl)
                    have hstart_ne : startU ≠ 0#usize := fun hs => hfirst0 ⟨hs, hhd0_eq⟩
                    have hg_s_ne : g.start ≠ 0 := fun h0 => hstart_ne (UScalar.eq_of_val_eq (by rw [← hg_start, h0]; rfl))
                    simp [r_new, hz_o, z0, zeroIf6, hg_s_ne]
                have hzok_same : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := by
                  intro z stored
                  have oldStored : q_base.zero = some z := hrnew_z.symm.trans stored
                  exact hqbase_zok z oldStored
                have headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header := by
                  intro z stored
                  have zeroOk := hzok_same z stored
                  exact addressed6_of_source_and_current_destination c e4 e6 g4 g6 hinv.cfgOk
                    z.header (wire p.val) zeroOk.head40 zeroOk.headerSource haddr
                    (hkey_new z stored _ _ _ rfl)
                have hmatch3 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new :=
                  v6_gather_nonfirst_slot_match c e4 e6 g4 g6 r0 atIdx startU endU newTot newReach ecn' key k q_base r_new g
                    ss0 ss3 bs0 bs3 hat_lt0 hvl0 hvl3 hblen0 hbs3_len hrinv0.wf.dataMaxAligned
                    rfl hcanon hkey_eq hgath0 hkey0 hq_nab (by have hm := hmatch0; rwa [hkey_eq] at hm) hqbase_pos hnov
                    hg_start hg_finish (by omega) rfl rfl rfl hrnew_z hsl3_eq hbs3_hd
                    (fun pos hpos => by
                      have h := hbs3_dt pos hpos
                      by_cases hin : startU.val ≤ pos ∧ pos < endU.val
                      · simp only [hin, ↓reduceIte]
                        rfl
                      · simp only [hin, ↓reduceIte] at h ⊢; exact h)
                    htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix
                have hrinv3 : ReasmInv mem (hostOf c e4 e6 g4 g6) r3 q1.reasm :=
                  hmk_rinv r3 ss3 bs3 hwf3 (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1))
                    (hearl3.trans (hearl2.trans hearl1)) hss3 hbs3 hss3_len hbs3_len
                    (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
                    (fun h => ⟨by rw [hsl3_eq, hgath0]; rfl, by rw [hsl3_eq], by rw [hsl3_eq]; exact hkey0, by rw [hrnext_eq]; exact hmatch3⟩)
                    hbs3_ot
                obtain ⟨a', s', hfin_op, hcore', hres'⟩ :=
                  v6_gather_finish_spec mem c e4 e6 g4 g6 s q hinv live hinv6 eff t heff_val heff_ge key rfl k hk_v6 r_new
                    hzok_same (fun input z stored => hqbase_live input z (hrnew_z.symm.trans stored))
                    headerAdmitted hpos_new hkey_new
                    atIdx r3 (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
                    ((hcnt3.trans (hcnt2.trans hcnt1)).trans hcnt0) ((hdm3.trans (hdm2.trans hdm1)).trans hdm0)
                    ((hhold3.trans (hhold2.trans hhold1)).trans hhold0) q1 (by simp only [q1, hrnext_eq, qrRest]) hrinv3
                    (fun ssc bsc hssc hbsc => by
                      rw [hss3, Result.ok.injEq] at hssc; subst hssc
                      rw [hbs3, Result.ok.injEq] at hbsc; subst hbsc
                      exact ⟨hvl3, by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq]; exact hkey0,
                        by rw [hdm3, hdm2, hdm1]; exact hmatch3⟩)
                have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') := by
                  rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                  refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                  simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                  change (if true = true then _ else _) = _; simp only [↓reduceIte]
                  by_cases hs0 : startU = 0#usize
                  · have hhd_ne : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
                    have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
                      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
                      rw [hx, hxv]
                    have hsl3_hdne : (ss3.val[atIdx.val]'hvl3).head ≠ 0#usize := by rw [hsl3_eq]; exact hhd_ne
                    simp only [hs0, ↓reduceIte]
                    refine v6_step_bind hss3 (v6_step_bind hsl3_idx ?_)
                    simp only [hsl3_hdne, ↓reduceIte]; exact hfin_op
                  · simp only [hs0, ↓reduceIte]; exact hfin_op
                have hnow' : s'.host.now.val = t := by rw [hcore'.now_eq]; exact heff_val
                rcases hres' with ⟨rfl, hrest⟩ | ⟨rfl, ⟨hhd, hlive⟩, hs4'⟩
                · rcases hrest with ⟨hinv', hinv6', hunf', hs4'⟩ | ⟨hfin, ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl ⟨rfl, hnow', hcore', q1, hstep1 (by rw [hrnext_eq]; exact hunf'), Or.inl ⟨hinv', hinv6', hs4'⟩⟩)⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl ⟨rfl, hnow', hcore', { q1 with held := some k },
                      hstep1_held (by rw [hrnext_eq]; exact hfin), Or.inr ⟨ev2, q2, hst2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, hs4_2⟩⟩)⟩
                · have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
                  have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
                    have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
                  have hr_eq : hhd.r = r_next :=
                    pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
                  exact fin ⟨.Held, s', hrun_full, Or.inr (Or.inr ⟨rfl, hnow', hcore', { q1 with held := some k },
                    hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩, ⟨hhd, hlive⟩, hs4'⟩)⟩

        · -- the fragment's end lies below the known end: `ends` refuses it
          have htot_ne : (ss0.val[atIdx.val]'hvl0).total ≠ reasm.UNKNOWN := fun hu => hE (Or.inl hu)
          have htot_lt : (ss0.val[atIdx.val]'hvl0).total.val < endU.val := by
            by_contra hge; exact hE (Or.inr (by omega))
          obtain ⟨r2, hends, hwf2x, hcnt2, hdm2, hhold2, hearl2, hmem2, hss2eq⟩ :=
            reasm_ends_bad_spec mem r1 atIdx endU f.more hwf1x (by rw [hcnt1]; exact hat_lt0)
              (fun ssx hssx h0 => by
                rw [hss1, Result.ok.injEq] at hssx; subst hssx
                rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
                  simp only [hss1_set, List.getElem_set_self]]
                exact ⟨htot_ne, htot_lt⟩)
          have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
              ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
            intro ssx hssx
            have hv := hss2eq ss1 ssx hss1 hssx
            exact ⟨by simp only [Slice.length] at hss1l ⊢; rw [hv]; exact hss1l,
              fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
          obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 hwf2x (hcnt2.trans hcnt1) (hdm2.trans hdm1)
            (hhold2.trans hhold1)
            (fun bsx hbsx => hbsrel1 bsx (by rw [hmem2] at hbsx; exact hbsx)) hss2_eq_all
          have hincons : ∃ f ∈ r_new.fragments, f.more = false ∧ ∃ g' ∈ r_new.fragments, f.finish < g'.finish := by
            have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
              rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu htot_ne; exact hl
            obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
            exact ⟨f_old, List.mem_append_left _ hf_mem, hf_m0, g, List.mem_append_right _ List.mem_cons_self,
              by rw [hf_fin, hg_finish]; exact htot_lt⟩
          have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
            refine ⟨r_next, List.mem_append_right _ List.mem_cons_self, hk_v6, ?_, by simp only [q1, hqr1_filter, hinv.heldNone]; simp⟩
            rw [hrnext_eq]; exact Or.inr (Or.inr hincons)
          obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
          have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r3 }) := by
            rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
            refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
            refine v6_step_bind hends ?_; change (if false = true then _ else _) = _
            simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl
          exact fin ⟨.Done, { host := host_eff, reasm := r3 }, hrun,
            Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, q1x, hstep1x,
              Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest }, hlift _ hdrop_ev, rfl, rfl, rfl, rfl, Or.inl rfl,
                hinv3, hinv6_rest, rfl⟩⟩)⟩
#print axioms v6_gather_carried_spec

theorem v6_gather_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', v6.gather mem s now cast p h at_f = ok (a, s') ∧
      ∃ s1 q0 pre, ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now) s s1 q q0 pre ∧
        IpInv mem c e4 e6 g4 g6 s1 q0 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧ q0.sent4 = q.sent4 ∧
        FragBody6 mem c e4 e6 g4 g6 t (if now > s.host.now then now else s.host.now) cast p at_f h.field.val
          s1 q0 a s' := by
  obtain ⟨a, s', run, s1, q0, pre, before, inv1, carried, sent4, body⟩ :=
    v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv True
      ⟨reasmV6Inv_stored hinv6, fun _ => hinv6⟩ hunf now t ht cast p h at_f hdec htail h40 hv6 haddr hsrc hdst
  have live0 := carried.2 True.intro
  have beforeLive : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
      s s1 q q0 pre := by
    rcases before with empty | ⟨ev, single, step, below, above, up, down, time, inv0, _, now0, sent0, core⟩
    · exact Or.inl empty
    · exact Or.inr ⟨ev, single, step, below, above, up, down, time, inv0, live0, now0, sent0, core⟩
  exact ⟨a, s', run, s1, q0, pre, beforeLive, inv1, live0, sent4,
    body.map (fun _ table => table.2 True.intro) (fun _ _ held => v6HeldCarried_live True.intro held)⟩

/-! ## `v6.deliver` -/

/-- **100% unconditional specification of `v6.deliver`**:
- Non-ICMP transport packets (`protocol ≠ 58`) NEVER check `host.icmp.len >= host.icmp.count`.
- Only accepted ICMPv6 packets (`protocol = 58`) may bail out when `0 < host.icmp.len` (`controlOnly`).
- Packets with `h.end > U32.MAX` refine `Whole.Step.recv6 ... .none` via `jumbograms6 = false`. -/
theorem v6_deliver_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (hend_le : h.end.val ≤ p.length) (hlim_eq : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none))
    (hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match h.tail with
           | .Upper pr a => .upper pr.val a.val
           | .Ipsec pr a => .ipsec pr.val a.val
           | .NoNext a => .noNext a.val
           | .Fragment a => .fragmentData (a.val + 8)))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a h', v6.deliver mem s.host now h link false p = ok (a, h') ∧
      (match a with | .Held | .Refused _ => False | _ => True) ∧
      ((a = .Done ∧ h' = s.host ∧
         q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ [] ∧
         ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
       (∃ (ds : List StackBoundary.Frame) (q0 : Whole.State),
         Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
           (ds.map (Whole.Ev.outTooBig t)) q0 ∧
         q0 = { q with owed := q0.owed } ∧
         (ds ≠ [] → h'.now.val = t) ∧
         (∃ h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe,
           IpInv mem c e4 e6 g4 g6 { s with host := h1 } q0 ∧ h1.limit.last = s.host.limit.last ∧
           (ds = [] → h1 = s.host) ∧ (ds ≠ [] → h1.now.val = t)) ∧
         ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         (((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∧ h'.now = s.host.now) ∨
          ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ h'.now.val = t)) ∧
         (match a with
          | .Done => (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = []
          | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
              (∀ pr d, u = .Upward (.Transport pr d) →
                40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                limit6 (wire d.packet.val) ≤ U32.max)
          | .Held | .Refused _ => False) ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
         q'.reasm = q.reasm ∧ q'.sent4 = q.sent4 ∧
         h'.limit = s.host.limit)) := by
  have hfitw : (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) := by
    have : (wire p.val).length = p.length := wire_length p.val; unfold limit6 payloadLength6 at hlim_eq; omega
  have hwf6 : WellFormed6 (wire p.val) := ⟨by simpa [wire_length] using h40, hv6, hfitw⟩
  have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) (by simpa [wire_length] using h40) hfitw hno_mj
  cases htl : h.tail with
  | Ipsec pr at_ =>
    rw [htl] at hcw_ok
    obtain ⟨hpr_ipsec, hwf_u⟩ := hto_wf.2.1 pr.val at_.val hcw_ok
    have hacc_eq : ∀ pr' pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' → pr' = pr.val := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_u] at this; injection this with h1 _; exact h1.symm
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨pr', pos', ha, _, h50, h51, _⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
      · rintro ⟨pos', ha⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
    exact ⟨.Done, s.host, by unfold v6.deliver; rw [htl], trivial,
      Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩⟩
  | NoNext a =>
    rw [htl] at hcw_ok
    have hwf_nn := hto_wf.2.2.1 a.val hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_nn] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host, by unfold v6.deliver; rw [htl], trivial,
      Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩⟩
  | Fragment a =>
    rw [htl] at hcw_ok
    obtain ⟨_, _, hwf_f⟩ := hto_wf.2.2.2.1 (a.val + 8) hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_f] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host, by unfold v6.deliver; rw [htl], trivial,
      Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩⟩
  | Upper pr at_ =>
    rw [htl] at hcw_ok
    have hwf_u := hto_wf.1 pr.val at_.val hcw_ok
    have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val := ⟨hwf6, haddr, hwf_u⟩
    have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    by_cases hgt32 : h.end > UScalar.cast .Usize core.num.U32.MAX
    · have hge_232 : 2 ^ 32 ≤ limit6 (wire p.val) := by
        have hlt : U32.max < h.end.val := by rw [← hmax32]; exact hgt32
        have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
        rw [← hlim_eq]; omega
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
        ⟨Or.inr ⟨rfl, rfl, hge_232⟩, rfl⟩
      exact ⟨.Done, s.host, by unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte], trivial,
        Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩⟩
    · have hend32 : h.end.val ≤ U32.max := by
        have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := fun hc => hgt32 hc
        rw [hmax32] at this; omega
      have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
        (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
        pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
      have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu).1
      have hle_at : at_.val ≤ h.end.val := by
        have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu).2
        have hpl_l : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
          unfold v6Payload slice; simp only [List.length_take, List.length_drop]
          have : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := hfitw
          omega
        unfold limit6 payloadLength6 at hlim_eq; omega
      by_cases h58 : pr = v6.ICMP6
      · have hpr58 : pr = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 at h58; exact h58
        subst hpr58
        -- From a host with room in its queue (`s.host` itself, or the settled one).
        have hicmp_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (qx : Whole.State),
            IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
            hx.icmp.len.val < hx.icmp.count.val →
            s.host.now.val ≤ hx.now.val → hx.now.val ≤ t → hx.limit = s.host.limit →
            ∃ a h', (do
                let (now1, host2) ← Host.tick mem hx now
                v6.icmp mem host2 now1 false p) = ok (a, h') ∧
              (match a with | .Held | .Refused _ => False | _ => True) ∧
              ∃ ev q',
                Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev q' ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ h'.now.val = t ∧
                (match a with
                 | .Done => (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = []
                 | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
                     (∀ pr d, u = .Upward (.Transport pr d) →
                       40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                       (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                       limit6 (wire d.packet.val) ≤ U32.max)
                 | .Held | .Refused _ => False) ∧
                IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
                q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 ∧ h'.limit = s.host.limit := by
          intro hx qx hinvx hroomx hge hle hlimx
          let eff : U64 := if now > hx.now then now else hx.now
          have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := by
            unfold Host.tick; dsimp only [eff]; split_ifs <;> rfl
          have heff_val : eff.val = t := by
            have hle' : hx.now.val ≤ max now.val s.host.now.val := ht ▸ hle
            rw [ht]; dsimp only [eff]; split_ifs with hg
            · have : hx.now.val < now.val := hg; omega
            · have : ¬ (hx.now.val < now.val) := hg; omega
          have heff_ge : hx.now.val ≤ eff.val := by
            dsimp only [eff]; split_ifs with hg
            · have : hx.now.val < now.val := hg; omega
            · exact le_refl _
          have hinv_eff := ipInv_with_now hinvx eff heff_ge
          obtain ⟨a, h', out, act, owe, q', hicmp_ok, hstep, ha_out, hinv', hcore', hlim'⟩ :=
            v6_icmp_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qx eff link p h at_
              hinv_eff hroomx hdec htl haddr hacc h40 hv6 h40_at hle_at hend_le hend32 hlim_eq hsrc hdst
          have hq_fields : q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
            obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact ⟨rfl, rfl⟩
          have hnow' : h'.now.val = t := by rw [hcore'.now_eq]; exact heff_val
          refine ⟨a, h', v6_step_bind htick hicmp_ok, by cases a <;> simp at ha_out ⊢,
            _, q', hstep, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow', ?_, hinv',
            hq_fields.1, hq_fields.2, hlim'.trans hlimx⟩
          cases a with
          | Done => rw [ha_out]; rfl
          | Up u =>
            cases hout : out with
            | none =>
              dsimp only at ha_out; rw [hout] at ha_out; unfold ReadUp6 at ha_out
              cases u with
              | Upward ua => cases ua <;> exact False.elim ha_out
              | ProbeDue _ _ => exact False.elim ha_out
            | transport pr' d' =>
              exact False.elim (by
                obtain ⟨hri, _⟩ := hstep
                rw [hout] at hri
                cases act <;> cases hri)
            | error pr' e' =>
              exact ⟨.upward (.error pr' e'), rfl, by rw [← hout]; exact ha_out,
                fun _ _ heq => by rw [heq, hout] at ha_out; exact False.elim ha_out⟩
          | Held | Refused _ => exact False.elim ha_out
        by_cases hfull : s.host.icmp.len >= s.host.icmp.count
        · obtain ⟨i', n', q0, ds, hsettle, hft, hnnil, hncons, hinv0⟩ :=
            IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
          have hdel_settle : v6.deliver mem s.host now h link false p =
              (if i'.len >= i'.count then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := i', now := n' })
               else do
                 let (now1, host2) ← Host.tick mem { s.host with icmp := i', now := n' } now
                 v6.icmp mem host2 now1 false p) := by
            unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hfull, hsettle]
          have hcnt_eq : i'.count = s.host.icmp.count := hft.count
          by_cases hfull1 : i'.len >= i'.count
          · -- Nothing was dropped: the queue is still full, and its head fits.
            have hle_cnt : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.2.2.1
            have hds : ds = [] := by
              have h1 := hft.len
              have h2 : i'.count.val ≤ i'.len.val := hfull1
              rw [hcnt_eq] at h2
              cases ds with
              | nil => rfl
              | cons _ _ => simp only [List.length_cons] at h1; omega
            have hi' : i' = s.host.icmp := hft.same hds
            have hn' : n' = s.host.now := hnnil hds
            subst hi' hn'
            refine ⟨.Done, s.host, by rw [hdel_settle]; simp only [hfull1, ↓reduceIte], trivial,
              Or.inl ⟨rfl, rfl, ?_, at_.val, hacc⟩⟩
            rw [← hft.rest]; intro hnil
            have h1 := hinv0.owed.2.2.2.2.2.1
            rw [hnil] at h1
            have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull
            simp only [List.length_nil] at h1
            have := hinv.owed.1
            omega
          · have hroom1 : i'.len.val < i'.count.val := by
              have : ¬ (i'.count.val ≤ i'.len.val) := fun hc => hfull1 hc; omega
            have hn_ge : s.host.now.val ≤ n'.val := by
              by_cases hd : ds = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : n'.val ≤ t := by
              rw [ht]
              by_cases hd : ds = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            obtain ⟨a, h', hk, ha_ok, ev, q', hstep, hbel, habv, hdwn, htm, hnow', hup, hinv', hqr', hqs', hlim'⟩ :=
              hicmp_from { s.host with icmp := i', now := n' } q0 hinv0 hroom1 hn_ge hn_le rfl
            refine ⟨a, h', by rw [hdel_settle]; simp only [hfull1, ↓reduceIte]; exact hk, ha_ok,
              Or.inr ⟨ds, q0, hft.runs, hq0, fun _ => hnow',
                ⟨{ s.host with icmp := i', now := n' }, hinv0, rfl, (fun hd => by rw [hft.same hd, hnnil hd]),
                  fun hd => (hncons hd).trans ht.symm⟩, ev, q', hstep, hbel, habv, hdwn,
                Or.inr ⟨htm, hnow'⟩, hup, hinv', by rw [hqr', hq0], by rw [hqs', hq0], hlim'⟩⟩
        · have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by
            have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull hc; omega
          obtain ⟨a, h', hk, ha_ok, ev, q', hstep, hbel, habv, hdwn, htm, hnow', hup, hinv', hqr', hqs', hlim'⟩ :=
            hicmp_from s.host q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _) rfl
          have hdel_ok : v6.deliver mem s.host now h link false p = ok (a, h') := by
            unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hfull]
            exact hk
          refine ⟨a, h', hdel_ok, ha_ok,
            Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, ev, q', hstep, hbel, habv, hdwn,
              Or.inr ⟨htm, hnow'⟩, hup, hinv', hqr', hqs', hlim'⟩⟩
      · have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; exact e))
        obtain ⟨u, rec6, htr_ok, hrecv6, hru6, htr_info⟩ :=
          v6_transport_spec c e4 e6 g4 g6 hinv.cfgOk h pr at_ link p h40 hv6 h40_at hle_at hend_le hend32
            hlim_eq hsrc hdst hno_mj hcw_ok haddr hacc hne58
        have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' := by
          rintro ⟨pos', ha'⟩; have h1 := hacc.2.2; have h2 := ha'.2.2; rw [h1] at h2; injection h2 with hp _; exact hne58 hp
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6)) q :=
          ⟨Or.inl ⟨hrecv6, hnot58⟩, rfl⟩
        exact ⟨.Up u, s.host, by
          unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, htr_ok], trivial,
          Or.inr ⟨[], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, .recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6), q, hstep,
            rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
            ⟨.upward (.transport pr.val rec6), rfl, hru6, fun pr' d heq => by
              obtain ⟨_, _, h40d, hv6d, haccd, hlimd⟩ := htr_info pr' d heq
              exact ⟨h40d, hv6d, ⟨at_.val, haccd⟩, hlimd⟩⟩, hinv, rfl, rfl, rfl⟩⟩

/-! ## `v6.arrive` -/

private theorem walkOptions_soft_only (cfg : Ipv6Config) (isHbh : Bool) (hStart pl : Nat) :
    ∀ (n pos : Nat) (bs : Bytes), bs.length ≤ n →
      ∀ e ∈ (walkOptions cfg isHbh hStart pl pos bs).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons _ _ => simp at hle
  | succ n ih =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons ty rest =>
      unfold walkOptions at he
      by_cases h0 : ty.toNat = 0
      · rw [v6_if_t h0] at he; exact ih (pos + 1) rest (by simp at hle; omega) e he
      · rw [v6_if_f h0] at he
        cases rest with
        | nil => cases he
        | cons len tail =>
          dsimp only at he
          by_cases hgt : len.toNat > tail.length
          · rw [v6_if_t hgt] at he; cases he
          · rw [v6_if_f hgt] at he
            have hdrop_le : (tail.drop len.toNat).length ≤ n := by simp at hle ⊢; omega
            by_cases h1 : ty.toNat = 1
            · rw [v6_if_t h1] at he; dsimp only at he
              simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨k, _, rfl⟩ | he
              · exact Or.inl ⟨_, rfl⟩
              · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
            · rw [v6_if_f h1] at he
              by_cases h5 : ty.toNat = 5 ∧ isHbh = true
              · rw [v6_if_t h5] at he
                by_cases hl2 : len.toNat ≠ 2
                · rw [v6_if_t hl2] at he; cases he
                · rw [v6_if_f hl2] at he; dsimp only at he
                  simp only [List.mem_append] at he
                  rcases he with he | he
                  · by_cases hmod : (pos - hStart) % 2 ≠ 0
                    · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                    · rw [v6_if_f hmod] at he; cases he
                  · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
              · rw [v6_if_f h5] at he
                by_cases h194 : ty.toNat = 194
                · rw [v6_if_t h194] at he
                  by_cases hnh : ¬ isHbh = true
                  · rw [v6_if_t hnh] at he; cases he
                  · rw [v6_if_f hnh] at he
                    by_cases hl4 : len.toNat ≠ 4
                    · rw [v6_if_t hl4] at he; cases he
                    · rw [v6_if_f hl4] at he
                      by_cases hpl0 : pl ≠ 0
                      · rw [v6_if_t hpl0] at he; cases he
                      · rw [v6_if_f hpl0] at he
                        by_cases hj : be32 (tail.take len.toNat) 0 ≤ 65535
                        · rw [v6_if_t hj] at he; cases he
                        · rw [v6_if_f hj] at he; dsimp only at he
                          simp only [List.mem_append] at he
                          rcases he with he | he
                          · by_cases hmod : (pos - hStart) % 4 ≠ 2
                            · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                            · rw [v6_if_f hmod] at he; cases he
                          · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                · rw [v6_if_f h194] at he
                  by_cases hrec : cfg.recognizesOption ty.toNat = true ∨ optionAction ty.toNat = 0
                  · rw [v6_if_t hrec] at he; exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                  · rw [v6_if_f hrec] at he; cases he

private theorem walkChain_upper_soft_only (cfg : Ipv6Config) (pl : Nat) :
    ∀ (n nh nhPos : Nat) (isFirst : Bool) (pos : Nat) (l : Bytes) (basePl pr at_ : Nat),
      l.length ≤ n →
      (walkChain cfg pl nh nhPos isFirst pos l basePl).result = .ok (.upper pr at_) →
      ∀ e ∈ (walkChain cfg pl nh nhPos isFirst pos l basePl).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    have hl0 : l.length = 0 := by omega
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext, v6_if_t (show l.length < 2 by omega)] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      have hl8 : l.length < 8 := by omega
      rw [v6_if_f hpl] at hres; simp only [hl8, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres
  | succ n ih =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext] at hres he
      by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at hres; cases hres
      rw [v6_if_f hl2] at hres he
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hfit, ↓reduceDIte] at hres he
        have hdrop_le : (l.drop (8 + 8 * byteAt l 1)).length ≤ n := by simp; omega
        by_cases hr : nh = nhRouting
        · rw [v6_if_t hr] at hres he
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [v6_if_t hsl] at hres; cases hres
          · rw [v6_if_f hsl] at hres he
            exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
        · rw [v6_if_f hr] at hres he
          cases hst : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some e0 => rw [hst] at hres; cases hres
          | none =>
            rw [hst] at hres he; simp only [List.mem_append] at he
            rcases he with he | he
            · exact walkOptions_soft_only cfg (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ (le_refl _) e he
            · exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
      · simp only [hfit, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      rw [v6_if_f hpl] at hres
      by_cases hl8 : l.length < 8
      · simp only [hl8, ↓reduceDIte] at hres; cases hres
      · simp only [hl8, ↓reduceDIte] at hres
        by_cases hc1 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
        · rw [v6_if_t hc1] at hres; cases hres
        · rw [v6_if_f hc1] at hres
          by_cases hc2 : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
          · rw [v6_if_t hc2] at hres
            have hdrop_le : (l.drop 8).length ≤ n := by simp; omega
            rw [v6_if_t h44, v6_if_f hpl] at he; simp only [hl8, ↓reduceDIte] at he
            rw [v6_if_f hc1, v6_if_t hc2] at he
            exact ih _ _ false _ (l.drop 8) basePl pr at_ hdrop_le hres e he
          · rw [v6_if_f hc2] at hres; split_ifs at hres <;> cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres

/-- The exact arrival result, sharing its source events and clock facts
between stored and live retained-fragment certificates. -/
abbrev ArriveBody6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop :=
      ReasmV6Inv (hostOf c e4 e6 g4 g6))
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe → Whole.State → Prop :=
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log))
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop := V6ZeroOk (hostOf c e4 e6 g4 g6)) : Prop :=
  (match a with | .Refused _ => False | _ => True) ∧
  ((a = .Done ∧ s' = s ∧
    q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ [] ∧
    ((∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
     (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e))) ∨
   (∃ s1 q0 pre, (ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
        s s1 q q0 pre zeroOk ∨ IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) ∧
     IpInv mem c e4 e6 g4 g6 s1 q0 ∧ tableOk q0.reasm ∧ q0.sent4 = q.sent4 ∧
     ∃ ev q',
     Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
     (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
     (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
     (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
     (((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
      ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
     ((a = .Done ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
       ((IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4) ∨
        (∃ ev2 q2,
          s'.host.now.val = t ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' ev2 q2 ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev2 = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev2 = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev2 = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev2 = [] ∧
          ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = none ∨
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = some t) ∧
          IpInv mem c e4 e6 g4 g6 s' q2 ∧ tableOk q2.reasm ∧ q2.sent4 = q.sent4))) ∨
      (∃ u u', a = .Up u ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [u'] ∧
        ReadUp6 u u' ∧
        (∀ pr d, u = .Upward (.Transport pr d) →
          40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
          (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
          limit6 (wire d.packet.val) ≤ U32.max) ∧
        IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4) ∨
      (a = .Held ∧ s'.host.now.val = t ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
        heldOk s' q' ∧ q'.sent4 = q.sent4))))

/-- Actual IPv6 arrival with stored fragment facts and a conditional live remainder:
- Non-ICMP transport packets NEVER bail out on `icmp.len >= icmp.count`!
- Only accepted ICMPv6 (`Accepted6 ... 58`) or malformed IPv6 (`Ipv6HasError`) can bail out when `0 < s.host.icmp.len.val` (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv6` (early drops) or `Whole.Step.frag6` (+ optional `abandon`/`dropReasm6`/`completeReasm*`/`Held` with `V6HeldCarried`).
- Preserves `IpInv` and stored facts; the incoming live guard also preserves live admission. -/
theorem v6_arrive_carried_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
        (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) := by
  have hquiet_done :
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
          (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)
          (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) := fun hstep harr =>
    ⟨.Done, s, harr, trivial, Or.inr ⟨s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), hinv, hinv6, rfl,
      .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, hinv6, rfl⟩⟩⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err refusal =>
    have herr_c : Ipv6HasError Ipv6Walk.C (wire p.val) (Ipv6Walk.spec6 refusal) := by
      cases refusal <;> exact hdec_spec
    have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (Ipv6Walk.spec6 refusal) :=
      (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) (Ipv6Walk.spec6 refusal)).mpr herr_c
    have hnot_acc : ∀ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos → pr = 50 ∨ pr = 51 := by
      intro pr pos hacc
      obtain ⟨⟨h40w, hv6w, hfitw⟩, _, hwf_u⟩ := hacc
      have hrest : v6EarlyHbhError Ipv6Walk.C (wire p.val) = some (Ipv6Walk.spec6 refusal) ∨
          ((wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
           (Ipv6Walk.spec6 refusal ∈ (ipv6Walk Ipv6Walk.C (wire p.val)).soft ∨
            ∃ es, (ipv6Walk Ipv6Walk.C (wire p.val)).result = .error es ∧ Ipv6Walk.spec6 refusal ∈ es)) := by
        cases refusal with
        | Truncated =>
          exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c
          have hfitw' : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := hfitw
          rcases herr_c with hlt | ⟨_, _, hlt⟩ <;> omega
        | BadVersion =>
          exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c; exact herr_c.2 hv6w
        | ExtOverrun _ | OptionOverrun _ | OptionUnrecognized _ _ | HopByHopMisplaced _
        | RoutingUnrecognized _ | FragmentMisaligned | FragmentTooLong _
        | FirstFragmentIncomplete | IpsecMalformed _ | JumboMalformed _ =>
          exact herr_c.2.2
      have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
          v6ValidJumboField (wire p.val) = none) := by
        intro hmj
        have hwalk_u := hwf_u
        unfold walkFrom at hwalk_u; rw [walk] at hwalk_u
        have hnh0 : byteAt (wire p.val) 6 = 0 := hmj.2.1
        have hmj_t : (true && (byteAt (wire p.val) 6 == 0) && (v6PayloadLength (wire p.val) == 0) &&
            (validJumbo6 (wire p.val)).isNone) = true := by
          simp only [hnh0, hmj.1, validJumbo6, hmj.2.2, Option.map_none, Option.isNone_none, beq_self_eq_true, Bool.and_self]
        have hne59 : ¬ (byteAt (wire p.val) 6 = 59) := by omega
        have hne0f : ¬ (byteAt (wire p.val) 6 = 0 ∧ true = false) := by intro ⟨_, h⟩; cases h
        have hne44 : ¬ (byteAt (wire p.val) 6 = 44) := by omega
        have hisext : byteAt (wire p.val) 6 = 0 ∨ byteAt (wire p.val) 6 = 60 ∨ byteAt (wire p.val) 6 = 43 := Or.inl hnh0
        have hne43 : ¬ (byteAt (wire p.val) 6 = 43) := by omega
        rw [v6_if_f hne59, v6_if_f hne0f, v6_if_f hne44, v6_if_t hisext, hmj_t] at hwalk_u
        dsimp only at hwalk_u; rw [v6_if_t rfl] at hwalk_u
        by_cases h48 : (wire p.val).length < 40 + (8 + 8 * byteAt (wire p.val) (40 + 1))
        · rw [v6_if_t h48] at hwalk_u; cases hwalk_u
        · rw [v6_if_f h48, v6_if_f hne43] at hwalk_u
          cases ho : options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val)))
              (byteAt (wire p.val) 6 == 0) (8 + 8 * byteAt (wire p.val) (40 + 1) - 2) (40 + 2)
              (40 + (8 + 8 * byteAt (wire p.val) (40 + 1))) <;>
            (rw [ho] at hwalk_u; cases hwalk_u)
      have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) h40w hfitw hno_mj
      cases hcw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error errs =>
        exact hto_wf.2.2.2.2 errs hcw pr pos hwf_u
      | ok tl =>
        cases tl with
        | ipsec pr' at' =>
          obtain ⟨h5051, hwk⟩ := hto_wf.2.1 pr' at' hcw
          rw [hwk] at hwf_u; injection hwf_u with h1 _; rw [← h1]; exact h5051
        | noNext at' =>
          have hwk := hto_wf.2.2.1 at' hcw; rw [hwk] at hwf_u; cases hwf_u
        | fragmentData at' =>
          obtain ⟨_, _, hwk⟩ := hto_wf.2.2.2.1 at' hcw; rw [hwk] at hwf_u; cases hwf_u
        | upper pr' at' =>
          exfalso
          rcases hrest with hearly | ⟨_, hwalk_e⟩
          · unfold v6EarlyHbhError at hearly
            by_cases hc : v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
                (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41
            · rw [v6_if_t hc] at hearly
              unfold ipv6Walk at hcw; rw [v6_if_f hno_mj] at hcw
              have hnh0 : v6NextHeader (wire p.val) = nhHopByHop := hc.2.1
              have hpl0 : v6PayloadLength (wire p.val) = 0 := hc.1
              rw [hnh0, hpl0] at hcw
              unfold walkChain at hcw
              have hne59 : ¬ (nhHopByHop = nhNoNext) := by decide
              have hne0f : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true) := by decide
              have hisext : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting := Or.inl rfl
              have hne43 : ¬ (nhHopByHop = nhRouting) := by decide
              rw [v6_if_f hne59, v6_if_f hne0f, v6_if_t hisext] at hcw
              by_cases hl2 : (v6Payload (wire p.val)).length < 2
              · rw [v6_if_t hl2] at hcw; cases hcw
              · rw [v6_if_f hl2] at hcw
                by_cases hfit8 : 8 + 8 * byteAt (v6Payload (wire p.val)) 1 ≤ (v6Payload (wire p.val)).length
                · simp only [hfit8, ↓reduceDIte] at hcw; rw [v6_if_f hne43] at hcw
                  have hb41 : byteAt (v6Payload (wire p.val)) 1 = byteAt (wire p.val) 41 := by
                    unfold v6Payload slice byteAt
                    rw [List.getElem?_take_of_lt (by unfold v6Payload slice at hl2; rw [List.length_take, List.length_drop] at hl2; omega),
                        List.getElem?_drop]
                  have hsl42 : slice (v6Payload (wire p.val)) 2 (8 + 8 * byteAt (v6Payload (wire p.val)) 1 - 2) =
                      slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
                    rw [hb41]; unfold v6Payload slice
                    rw [List.drop_take, List.take_take, List.drop_drop]
                    have hle8 : 8 + 8 * byteAt (wire p.val) 41 ≤ v6PacketPayloadLength (wire p.val) := by
                      rw [hb41] at hfit8; unfold v6Payload slice at hfit8; rw [List.length_take, List.length_drop] at hfit8; omega
                    congr 1; omega
                  rw [hsl42, show decide True = true from rfl, show (40 : Nat) + 2 = 42 from rfl, hearly] at hcw; cases hcw
                · simp only [hfit8, ↓reduceDIte] at hcw; cases hcw
            · rw [v6_if_f hc] at hearly; cases hearly
          · rcases hwalk_e with hsm | ⟨es, heq, _⟩
            · unfold ipv6Walk at hsm hcw; rw [v6_if_f hno_mj] at hsm hcw
              have hsoft := walkChain_upper_soft_only Ipv6Walk.C _ _ _ _ _ _ _ _ _ _ (le_refl _) hcw _ hsm
              cases refusal <;> rcases hsoft with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Ipv6Walk.spec6] at h
            · rw [hcw] at heq; cases heq
    have hstep_quiet : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨pr, pos, ha, _, h50, h51, _⟩; rcases hnot_acc pr pos ha with rfl | rfl <;> contradiction
      · rintro ⟨pos, ha⟩; rcases hnot_acc 58 pos ha with h | h <;> omega
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact v6_step_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none =>
      exact hquiet_done hstep_quiet (by unfold v6.arrive; exact v6_step_bind hdec_ok (v6_step_bind hends_eq rfl))
    | some fixed =>
      obtain ⟨h40w, hv6, _, _, _, hfsrc, hfdst⟩ := hfix_spec
      have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      by_cases hsok : bsok = true
      · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s q hinv fixed.destination)
        by_cases hus : b_us = true
        · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
            have h40w' : 40 ≤ (wire p.val).length := h40w
            have hfsrc' : fixed.source.val = v6Src (wire p.val) := hfsrc
            have hfdst' : fixed.destination.val = v6Dst (wire p.val) := hfdst
            rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) h40w']
            rw [source6_eq _ h40w', destination6_eq _ h40w', ← hfsrc', ← hfdst']
            exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have hcast32 : ∀ (u : Usize), ¬ (u > UScalar.cast .Usize core.num.U32.MAX) → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hle
            have hu : u.val ≤ U32.max := by have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < u.val := fun h => hle h; omega
            rw [UScalar.cast_val_eq]
            have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          have hpo_spec : ∃ op, v6.problem_of refusal = ok op ∧
              match op with
              | none => True
              | some prob =>
                prob.code.val ≤ 3 ∧
                (Ipv6Walk.spec6 refusal).report = .parameterProblem prob.code.val prob.pointer.val ∧
                (prob.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) := by
            cases refusal with
            | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | IpsecMalformed _ =>
              exact ⟨none, by unfold v6.problem_of; rfl, trivial⟩
            | OptionUnrecognized pos act =>
              by_cases hlt2 : act < 2#u8
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_t hlt2], trivial⟩
              · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
                · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
                · have hge2 : 2 ≤ act.val := by scalar_tac
                  refine ⟨some { code := 2#u8, pointer := UScalar.cast .U32 pos, group := decide (act = 2#u8) }, ?_, by dsimp only; decide,
                    by simp [Ipv6Walk.spec6, Ipv6Error.report, hge2, hcast32 pos hgt], ?_⟩
                  · unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
                  · simp only [Ipv6Walk.spec6, Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
                    exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
            | HopByHopMisplaced pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 1#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | RoutingUnrecognized pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | FragmentMisaligned =>
              have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
                intro h; have : U32.max < 4 := by rw [← hmax32]; exact h
                have : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
                omega
              refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 4#usize, group := false }, ?_, by decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 4#usize hng], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
            | FragmentTooLong pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | FirstFragmentIncomplete =>
              have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by intro h; have : (0#usize : Usize).val = 0 := rfl; scalar_tac
              refine ⟨some { code := 3#u8, pointer := UScalar.cast .U32 0#usize, group := false }, ?_, by decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 0#usize hng], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
            | JumboMalformed pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          obtain ⟨op, hop_ok, hop_spec⟩ := hpo_spec
          cases op with
          | none =>
            exact hquiet_done hstep_quiet (by
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]; exact v6_step_bind hop_ok rfl)
          | some prob =>
            obtain ⟨hcle, hrep_eq, hgrp_iff⟩ := hop_spec
            -- From a host with room in its queue (`s.host` itself, or the settled one).
            have hpar_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (qx : Whole.State),
                IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
                hx.icmp.len.val < hx.icmp.count.val →
                s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
                ∃ h' ev q', (do
                    let (now1, h1) ← Host.tick mem hx now
                    let h2 ← v6.parameter mem h1 now1 link p prob
                    ok (fictionet_core.layer.Arrival.Done, ({ host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe))) =
                    (ok (fictionet_core.layer.Arrival.Done, { s with host := h' }) : Result (fictionet_core.layer.Arrival
                      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
                        (fictionet_interface_datagrams.Errored (Slice U8)))
                      fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)) ∧
                  Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev q' ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ h'.now.val = t ∧
                  IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
                  q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
              intro hx qx hinvx hroomx hge hle
              let eff : U64 := if now > hx.now then now else hx.now
              have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := by
                unfold Host.tick; dsimp only [eff]; split_ifs <;> rfl
              have heff_val : eff.val = t := by
                have hle' : hx.now.val ≤ max now.val s.host.now.val := ht ▸ hle
                rw [ht]; dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · have : ¬ (hx.now.val < now.val) := hg; omega
              have heff_ge : hx.now.val ≤ eff.val := by
                dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · exact le_refl _
              have hinv_eff := ipInv_with_now hinvx eff heff_ge
              obtain ⟨h', hpar_ok, hcore', hpar_res⟩ :=
                v6_parameter_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qx eff link p prob
                  (Ipv6Walk.spec6 refusal) hinv_eff rfl h40p hv6 haddr herr_host hcle hrep_eq hgrp_iff
              rcases hpar_res with ⟨owe, q', hstep_p, hinv'⟩ | ⟨_, hlen_eq⟩
              · have hnow' : h'.now.val = t := by rw [hcore'.now_eq]; exact heff_val
                have hq_fields : q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
                  obtain ⟨_, hq'⟩ := hstep_p; rw [hq']; exact ⟨rfl, rfl⟩
                refine ⟨h', _, q', v6_step_bind htick (v6_step_bind hpar_ok rfl), hstep_p,
                  rfl, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow', hinv', hq_fields.1, hq_fields.2⟩
              · exfalso; change hx.icmp.len.val = hx.icmp.count.val at hlen_eq; omega
            have harr_pre : ∀ (k : Result (fictionet_core.layer.Arrival
                  (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
                    (fictionet_interface_datagrams.Errored (Slice U8)))
                  fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)),
                (if s.host.icmp.len >= s.host.icmp.count then do
                   let h ← Host.settle_owed mem s.host now
                   if h.icmp.len >= h.icmp.count then ok (fictionet_core.layer.Arrival.Done, { host := h, reasm := s.reasm })
                   else do
                     let (now1, h1) ← Host.tick mem h now
                     let h2 ← v6.parameter mem h1 now1 link p prob
                     ok (fictionet_core.layer.Arrival.Done, { host := h2, reasm := s.reasm })
                 else do
                   let (now1, h1) ← Host.tick mem s.host now
                   let h2 ← v6.parameter mem h1 now1 link p prob
                   ok (fictionet_core.layer.Arrival.Done, ({ host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe))) = k →
                v6.arrive mem s now link p = k := by
              intro k hk
              rw [← hk]
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
              refine v6_step_bind hop_ok ?_; rfl
            by_cases hfull : s.host.icmp.len >= s.host.icmp.count
            · obtain ⟨i', n', q0, ds, hsettle, hft, hnnil, hncons, hinv0⟩ :=
                IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
              have hcnt_eq : i'.count = s.host.icmp.count := hft.count
              by_cases hfull1 : i'.len >= i'.count
              · -- Nothing was dropped: the queue is still full, and its head fits.
                have hds : ds = [] := by
                  have h1 := hft.len
                  have h2 : i'.count.val ≤ i'.len.val := hfull1
                  have h3 : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.2.2.1
                  rw [hcnt_eq] at h2
                  cases ds with
                  | nil => rfl
                  | cons _ _ => simp only [List.length_cons] at h1; omega
                have hi' : i' = s.host.icmp := hft.same hds
                have hn' : n' = s.host.now := hnnil hds
                have harr_bail0 : v6.arrive mem s now link p =
                    ok (.Done, { s with host := { s.host with icmp := i', now := n' } }) := by
                  apply harr_pre
                  simp only [hfull, ↓reduceIte, hsettle, bind_ok]
                  show (if i'.len >= i'.count then _ else _) = _
                  simp only [hfull1, ↓reduceIte]
                subst hi' hn'
                have harr_bail : v6.arrive mem s now link p = ok (.Done, s) := harr_bail0
                refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨Ipv6Walk.spec6 refusal, herr_host⟩⟩⟩
                rw [← hft.rest]; intro hnil
                have h1 := hinv0.owed.2.2.2.2.2.1
                rw [hnil] at h1
                have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull
                simp only [List.length_nil] at h1
                have := hinv.owed.1
                omega
              · have hroom1 : i'.len.val < i'.count.val := by
                  have : ¬ (i'.count.val ≤ i'.len.val) := fun hc => hfull1 hc; omega
                have hn_ge : s.host.now.val ≤ n'.val := by
                  by_cases hd : ds = []
                  · rw [hnnil hd]
                  · rw [hncons hd]; exact Nat.le_max_right _ _
                have hn_le : n'.val ≤ t := by
                  rw [ht]
                  by_cases hd : ds = []
                  · rw [hnnil hd]; exact Nat.le_max_right _ _
                  · rw [hncons hd]
                have hq0 := hft.stateEq
                obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
                  hpar_from { s.host with icmp := i', now := n' } q0 hinv0 hroom1 hn_ge hn_le
                have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                  apply harr_pre
                  simp only [hfull, ↓reduceIte, hsettle, bind_ok]
                  show (if i'.len >= i'.count then _ else _) = _
                  simp only [hfull1, ↓reduceIte]
                  exact hk
                exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                  Or.inr ⟨{ s with host := { s.host with icmp := i', now := n' } }, q0, ds.map (Whole.Ev.outTooBig t),
                    Or.inr ⟨ds, rfl, hft.runs, hq0, hinv0, ⟨_, rfl⟩, rfl, (fun hd => by rw [hft.same hd, hnnil hd]),
                      fun hd => (hncons hd).trans ht.symm⟩,
                    hinv0, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
                    Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr', hq0]; exact hinv6, by rw [hqs', hq0]⟩⟩⟩⟩
            · have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by
                have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull hc; omega
              obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
                hpar_from s.host q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
              have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                apply harr_pre
                simp only [hfull, ↓reduceIte]
                exact hk
              exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                Or.inr ⟨s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), hinv, hinv6, rfl, ev, q', hstep_p, hbel, habv, hdwn,
                  Or.inr ⟨htm, hnow'⟩,
                  Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hqs'⟩⟩⟩⟩
        · exact hquiet_done hstep_quiet (by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
      · exact hquiet_done hstep_quiet (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
    have hlim_eq : h.end.val = limit6 (wire p.val) := hend_eq
    have hend_le : h.end.val ≤ p.length := by rw [hlim_eq]; simpa [wire_length] using hfitp
    have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        v6ValidJumboField (wire p.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean
      rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [v6_if_t h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
      · rw [v6_if_f h48] at hmean; cases hmean
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val
             | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val
             | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t0 =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean
        have ht0 : m.tail = t0 := by rw [← hmean]
        rw [← ht0, hmtail]; rfl
    have hends_ok : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s q hinv h.destination)
      by_cases hus : b_us = true
      · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          have h40w' : 40 ≤ (wire p.val).length := hcond.1
          have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) h40w']
          rw [source6_eq _ h40w', destination6_eq _ h40w', ← hsrc', ← hdst']
          exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
        cases htl : h.tail with
        | Fragment at_f =>
          obtain ⟨a, s', hgath_ok, s1, q0, pre, hpre, hinv1, hinv6_1, hs4x, hbody⟩ :=
            v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv live hinv6 hunf now t ht link p h at_f hdec_ok htl h40p hcond.2.2 haddr
              hsrc_eq hdst_eq
          have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact hgath_ok
          rcases hbody with ⟨rfl, hs_eq, hst⟩ | ⟨rfl, hnow', _, q1, hst1, hrest⟩ | ⟨rfl, hnow', _, q1, hst1, hhd_d, hs4'⟩
          · subst hs_eq
            exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s', q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .recv6 (wire p.val) (link != .Unicast) .none, q0, hst,
                rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv1, hinv6_1, hs4x⟩⟩⟩⟩
          · refine ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .frag6 t (wire p.val) (link != .Unicast) at_f.val h.field.val,
                q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
            rcases hrest with ⟨hi, hi6, hs4''⟩ | ⟨ev2, q2, hst2, b1, b2, b3, b4, b5, hi2, hi62, hs42⟩
            · exact Or.inl ⟨hi, hi6, hs4''.trans hs4x⟩
            · exact Or.inr ⟨ev2, q2, hnow', hst2, b1, b2, b3, b4, b5, hi2, hi62, hs42.trans hs4x⟩
          · exact ⟨.Held, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .frag6 t (wire p.val) (link != .Unicast) at_f.val h.field.val,
                q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩,
                Or.inr (Or.inr ⟨rfl, hnow', rfl, hhd_d, hs4'.trans hs4x⟩)⟩⟩
        | Upper _ _ | Ipsec _ _ | NoNext _ =>
          obtain ⟨a, h', hdel_ok, ha_ok, hres⟩ :=
            v6_deliver_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos now t ht link p h hdec_ok h40p hcond.2.2
              hend_le hlim_eq hsrc_eq hdst_eq hno_mj hcw_ok haddr
          have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact v6_step_bind hdel_ok rfl
          rcases hres with ⟨rfl, rfl, hrest, hacc58⟩ |
              ⟨ds, q0, hruns0, hq0, hnow0, ⟨h1, hinv1, hlim1, hnil1, hcons1⟩, ev, q', hst, hbel, habv, hdwn, htm, hup, hinv', hqr', hs4', _⟩
          · exact ⟨.Done, s, harr_ok, trivial, Or.inl ⟨rfl, rfl, hrest, Or.inl hacc58⟩⟩
          · refine ⟨a, { s with host := h' }, harr_ok, by cases a <;> simp at ha_ok ⊢,
              Or.inr ⟨{ s with host := h1 }, q0, ds.map (Whole.Ev.outTooBig t),
                Or.inr ⟨ds, rfl, hruns0, hq0, hinv1, ⟨h1, rfl⟩, hlim1, (fun hd => by rw [hnil1 hd]), hcons1⟩,
                hinv1, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hst, hbel, habv, hdwn, ?_, ?_⟩⟩
            · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
              · refine Or.inl ⟨htn, ?_⟩
                by_cases hd : ds = []
                · show h'.now = h1.now; rw [hnw, hnil1 hd]
                · exact UScalar.eq_of_val_eq ((hnow0 hd).trans (hcons1 hd).symm)
              · exact Or.inr ⟨hts, hnw⟩
            cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hs4'⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6, hs4'⟩)
            | Held | Refused _ => exact False.elim ha_ok
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hcond.1] at ha
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [destination6_eq _ hcond.1, ← hdst'] at ha
          have := ha.2; rw [← hus_val, Bool.eq_false_iff.mpr hus] at this; cases this
        have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
          ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hna ha.2.1, fun ⟨_, ha⟩ => hna ha.2.1⟩, rfl⟩
        exact hquiet_done hstep_na (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
          refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
    · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
        intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hcond.1] at ha
        have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
        rw [source6_eq _ hcond.1, ← hsrc'] at ha
        exact hsok (hsrc_ok_iff.mpr ha.1)
      have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
        ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hna ha.2.1, fun ⟨_, ha⟩ => hna ha.2.1⟩, rfl⟩
      exact hquiet_done hstep_na (by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])

#print axioms v6_arrive_carried_spec

theorem v6_arrive_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s' := by
  obtain ⟨a, s', run, allowed, result⟩ :=
    v6_arrive_carried_spec mem c e4 e6 g4 g6 s q hinv True
      ⟨reasmV6Inv_stored hinv6, fun _ => hinv6⟩ hunf hcnt_pos now t ht link p
  refine ⟨a, s', run, allowed, ?_⟩
  rcases result with control |
    ⟨s1, q0, pre, before, inv0, carried0, sent0, ev, q', step, below, above, down, time, disposition⟩
  · exact Or.inl control
  · have live0 := carried0.2 True.intro
    have beforeLive : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
        s s1 q q0 pre ∨ IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre := by
      rcases before with arrival | settled
      · rcases arrival with empty | ⟨event, single, next, bel, abv, upward, dwn, clk, inv1, _, now1, sent1, core⟩
        · exact Or.inl (Or.inl empty)
        · exact Or.inl (Or.inr ⟨event, single, next, bel, abv, upward, dwn, clk, inv1, live0, now1, sent1, core⟩)
      · exact Or.inr settled
    refine Or.inr ⟨s1, q0, pre, beforeLive, inv0, live0, sent0, ev, q', step, below, above, down, time, ?_⟩
    rcases disposition with ⟨done, up, final⟩ |
      ⟨u, u', raised, up, read, transport, inv', carried, sent⟩ | ⟨held, clock, up, data, sent⟩
    · refine Or.inl ⟨done, up, ?_⟩
      rcases final with ⟨inv', carried, sent⟩ |
        ⟨event, q2, clock, next, bel, abv, upward, dwn, clk, inv', carried, sent⟩
      · exact Or.inl ⟨inv', carried.2 True.intro, sent⟩
      · exact Or.inr ⟨event, q2, clock, next, bel, abv, upward, dwn, clk, inv', carried.2 True.intro, sent⟩
    · exact Or.inr (Or.inl ⟨u, u', raised, up, read, transport, inv', carried.2 True.intro, sent⟩)
    · exact Or.inr (Or.inr ⟨held, clock, up, v6HeldCarried_live True.intro data, sent⟩)

#print axioms v6_gather_spec
#print axioms v6_arrive_spec

end IpLayerV6

