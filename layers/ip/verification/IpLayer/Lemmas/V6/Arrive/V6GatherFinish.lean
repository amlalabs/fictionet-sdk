import IpLayer.Lemmas.Sound
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic
import IpLayer.Inv.Reasm.Builders
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.StepEvict

/-! # The end of `v6.gather`

`v6_gather_finish_static_spec` and `v6_gather_finish_spec`: complete the slot and run `v6.reassembled`, or
leave it gathering. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What finishing an IPv6 gather gives: completion runs `v6.reassembled` when the slot is complete; the arrival `a`, state `s'`, and the steps it takes. -/
structure GatherFinishStaticPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (eff : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (atIdx : Usize)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State)
    (host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete mem r_cur atIdx
    if b4 then v6.reassembled mem { s with host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) = ok (a, s')
  core : HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6, has_pmtu6 := host_eff.has_pmtu6 }
  outcome : ((a = .Done ∧
     ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
         q1.sent4 = q.sent4) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ag qa ev2 q2, AgedRun6 c e4 e6 g4 g6 t { q1 with held := some k } ag qa ∧
        SilentStep6 mem c e4 e6 g4 g6 t s' q (ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6))) qa ev2 q2))) ∨
    (a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q1 with held := some k }) ∧ q1.sent4 = q.sent4))

/-- Shared tail of `v6.gather`: once the slot matches `q1.reasm`, run `complete` and
(when complete) `v6.reassembled`. -/
theorem v6_gather_finish_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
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
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State)
    (kr : FictionetSpec.Ip.Host.Key)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
    ∃ a s',
      GatherFinishStaticPost mem c e4 e6 g4 g6 q eff t k r_new s atIdx r_cur q1 host_eff a s' := by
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
  have hinv_q1 : IpInv mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] } :=
    IpInvFrame.inv_frame hinv_eff [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
        (by ip_frame_same [hcnt_c, hdm_c, hhold_c])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv_c
          case reasmV4Ok =>
            intro k0 r0' hm0 hv40
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
            · exfalso
              have hk0_eq : k0 = k := (Prod.mk.inj hpair).1
              obtain ⟨_, _, _, _, hk4⟩ := hv40; obtain ⟨_, _, _, hk6⟩ := hk_v6
              rw [hk0_eq, hk6] at hk4; cases hk4
          case sound =>
            intro k0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
            · rw [(Prod.mk.inj hpair).2]
              exact IpLayerSound.sound_of_slot hmatch_c hgath_c (hswfsc atIdx.val hat_lt)
          case v4Live =>
            intro s0 d0 p0 i0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
            · exfalso
              have hk0_eq : Key.v4 s0 d0 p0 i0 = k := (Prod.mk.inj hpair).1
              obtain ⟨_, _, _, hk6⟩ := hk_v6
              rw [hk6] at hk0_eq; cases hk0_eq)
  have hinv6_q1 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6))
      (q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)]) :=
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
    exact ⟨.Done, { s with host := host_eff, reasm := r_cur },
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
      v6_reassembled_static_spec mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] }
        hinv_q1 (protocolConfig6 (hostOf c e4 e6 g4 g6)) hinv6_q1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2)
        (hkey_new z_fin hfin_c.2.2)
    refine ⟨a', s',
      { run_ok := by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact hre.reassembled_ok
        core := hre.core
        outcome := ?_ }⟩
    rcases hre.outcome with ⟨rfl, hhd_d⟩ | ⟨rfl, ag, qa, ev2, q2, hag, hsilent⟩
    · exact Or.inr ⟨rfl, hhd_d, rfl⟩
    · have htm2 := hsilent.time
      rw [heff_val] at htm2
      rw [heff_val] at hag
      exact Or.inl ⟨rfl, Or.inr ⟨⟨_, z_fin, hfin_c⟩, ag, qa, ev2, q2, hag,
        { hsilent with time := htm2, sent4_eq := hsilent.sent4_eq }⟩⟩


/-- What finishing an IPv6 gather gives, with the carried reassembly invariant. -/
structure GatherFinishPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (live : Prop) (eff : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (atIdx : Usize)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State)
    (host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete mem r_cur atIdx
    if b4 then v6.reassembled mem { s with host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) = ok (a, s')
  core : HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6, has_pmtu6 := host_eff.has_pmtu6 }
  outcome : ((a = .Done ∧
     ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm ∧ (¬ ∃ n z, Finished r_new n z) ∧
         q1.sent4 = q.sent4) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ag qa ev2 q2, AgedRun6 c e4 e6 g4 g6 t { q1 with held := some k } ag qa ∧
        SilentStep6 mem c e4 e6 g4 g6 t s' q (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) qa ev2 q2))) ∨
    (a = .Held ∧ V6HeldCarried mem c e4 e6 g4 g6 live s' { q1 with held := some k } ∧ q1.sent4 = q.sent4))

theorem v6_gather_finish_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hzeroLive : live → ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State)
    (kr : FictionetSpec.Ip.Host.Key)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
    ∃ a s',
      GatherFinishPost mem c e4 e6 g4 g6 q live eff t k r_new s atIdx r_cur q1 host_eff a s' := by
  intro host_eff
  have carriedQ1 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm := by
    rw [hq1_eq]
    exact reasmV6Carried_append_v6 (reasmV6Carried_filter hinv6 _) hzok_new hzeroLive hpos_new hkey_new
  obtain ⟨a, s', hfin⟩ := v6_gather_finish_static_spec mem c e4 e6 g4 g6 s q hinv
    hinv6.1 eff t heff_val heff_ge heff_lt key hkv6 k hk_v6 r_new
    hzok_new headerAdmitted hpos_new hkey_new
    atIdx r_cur hat_lt hcnt_c hdm_c hhold_c q1 kr hq1_eq hrinv_c hslot_c
  refine ⟨a, s',
    { run_ok := hfin.run_ok
      core := hfin.core
      outcome := ?_ }⟩
  rcases hfin.outcome with ⟨done, result⟩ | ⟨held, ⟨data⟩, sent4⟩
  · refine Or.inl ⟨done, ?_⟩
    rcases result with ⟨inv', _, unfinished, sent4⟩ | ⟨finished, ag, qa, ev, q2, hag, silent⟩
    · exact Or.inl ⟨inv', carriedQ1, unfinished, sent4⟩
    · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
        intro t p group position field equal
        have below := silent.below
        rw [equal] at below
        change [Whole.Below.input (.ipv6 p group)] = [] at below
        contradiction
      have noEvict : ∀ t p group position field old, ev ≠ .evictReasm6 t p group position field old := by
        intro t p group position field old equal
        have below := silent.below
        rw [equal] at below
        change [Whole.Below.input (.ipv6 p group)] = [] at below
        contradiction
      exact Or.inr ⟨finished, ag, qa, ev, q2, hag,
        { silent with
          table := ⟨silent.table, fun input => (reasmV6Entries_of_step silent.step noFragment
            (by rw [hag.reasm_eq]; exact carriedQ1.2 input)).resolve_right
            (fun ⟨t, p, g, pos, fld, old, _, h, _⟩ => noEvict t p g pos fld old h)⟩ }⟩
  · exact Or.inr ⟨held, ⟨data, fun input => reasmV6Inv_filter (carriedQ1.2 input) _⟩, sent4⟩

end IpLayerV6
