import IpLayer.Inv.Reasm.FrameTactic
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc

/-! The reassembly and IP invariants after gathering or dropping an IPv6 fragment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- Freeing the affected slot preserves the IP invariant for the remaining table. -/
theorem v6GatherFreeDrop
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4)
      (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
      (p : Slice U8) (at_f : Usize) (heff_lt : (if now > s_o.host.now then now else s_o.host.now).val < U64.max)
      (key : reasm.Key) (hcanon : KeyCanonical key)
      (hkey_eq : keyOf key = Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f))
      (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
      (heff_ge : s.host.now.val ≤ (if now > s_o.host.now then now else s_o.host.now).val) (atIdx : Usize)
      (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (hcnt0 : r0.count = s.reasm.count)
      (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding) (hat_lt0 : atIdx.val < r0.count.val)
      (qr0 : List (Key × Reassembly)) (hrinv0 : ReasmInv mem (hostOf c e4 e6 g4 g6) r0 qr0) (ss0 : Slice reasm.Slot)
      (bs0 : Slice U8) (hsl0 : ReasmSlices mem r0 ss0 bs0) (hblen0 : r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length)
      (hvl0 : atIdx.val < ss0.val.length) (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = reasm.Phase.Gathering)
      (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
      (hpw_rest :
        List.Pairwise (fun a b => a.1 ≠ b.1)
          (List.filter
            (fun e => decide (e.1 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f))) q.reasm))
      (hact_qr0 :
        ∀ i < r0.count.val,
          ∀ (hilen : i < ss0.val.length),
            (ss0.val[i]'hilen).phase.isActive = true →
              ∃ q,
                (keyOf (ss0.val[i]'hilen).key, q) ∈ qr0 ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 i (ss0.val[i]'hilen) (keyOf (ss0.val[i]'hilen).key) q)
      (hqr_act0 : ∀ (k : Key) (q : Reassembly), (k, q) ∈ qr0 → ∃ i, ActiveSlotFor (hostOf c e4 e6 g4 g6) r0 ss0 bs0 k q i)
      (hmem_rest_iff :
        ∀ (k0 : Key) (q0 : Reassembly),
          k0 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f) →
            ((k0, q0) ∈ qr0 ↔
              (k0, q0) ∈
                List.filter
                  (fun e => decide (e.1 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f)))
                  q.reasm))
      (hhold_ne0 : r0.holding.val ≠ atIdx.val) :
      let eff := if now > s_o.host.now then now else s_o.host.now;
      let k := Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f);
      let qrRest := List.filter (fun e => decide (e.1 ≠ k)) q.reasm;
      let host_eff := { s.host with now := eff };
      ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        ReasmWfExc mem r_x atIdx.val →
          r_x.count = r0.count →
            r_x.data_max = r0.data_max →
              r_x.holding = r0.holding →
                (∀ (bsx : Slice U8),
                    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
                      bsx.length = bs0.length ∧
                        ∀ (j : ℕ),
                          j ≠ atIdx.val →
                            ∀ (pos : ℕ),
                              slotBase r0.data_max.val j ≤ pos →
                                pos < slotBase r0.data_max.val (j + 1) → (↑bsx)[pos]? = (↑bs0)[pos]?) →
                  (∀ (ssx : Slice reasm.Slot),
                      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
                        ∃ (hssx_len : ssx.length = ss0.length),
                          ∀ (i : ℕ) (hi : i < ssx.val.length), i ≠ atIdx.val →
                            ssx.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hssx_len)) →
                    ∃ r_f,
                      reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
                        IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f }
                          { q with reasm := qrRest } := by
  intro eff k qrRest host_eff r_x hwfx hcntx hdmx hholdx hbsrel hssx_eq
  have huniq0 := hsl0.keys_distinct
  obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
  have hssx := hslx.slots_ref
  have hbsx := hslx.memory_ref
  have hcntx_le := hslx.count_le
  have hblenx := hslx.memory_fit
  have hswfsx := hslx.slot_wf
  have hheldx := hslx.held_iff
  have huniqx := hslx.keys_distinct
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
  obtain ⟨r_f, hfree_post⟩ :=
    reasm_free_other_exc_spec mem (hostOf c e4 e6 g4 g6) r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
      hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0)
      hpw_rest hslices
  have hfree := hfree_post.ok_eq
  have hrinv_f := hfree_post.inv
  have hcf := hfree_post.count_eq
  have hdf := hfree_post.data_max_eq
  have hhf := hfree_post.holding_eq
  have hinv_eff := IpLayerV4.ipInv_with_now hinv eff heff_ge heff_lt
  refine ⟨r_f, hfree,
    { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
      pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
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

/-- Updating an active slot with the same deadline preserves the reassembly invariant. -/
theorem v6GatherUpdatedReasmInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4)
      (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (p : Slice U8) (at_f : Usize) (key : reasm.Key)
      (hcanon : KeyCanonical key)
      (hkey_eq : keyOf key = Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f))
      (q : State) (atIdx : Usize) (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
      (hat_lt0 : atIdx.val < r0.count.val) (qr0 : List (Key × Reassembly)) (hrinv0 : ReasmInv mem (hostOf c e4 e6 g4 g6) r0 qr0)
      (ss0 : Slice reasm.Slot) (bs0 : Slice U8) (hsl0 : ReasmSlices mem r0 ss0 bs0) (hcnt0_le : r0.count.val ≤ ss0.length)
      (hblen0 : r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length)
      (hvl0 : atIdx.val < ss0.val.length) (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = reasm.Phase.Gathering)
      (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key) (r_next : Reassembly)
      (hqr1_pw :
        List.Pairwise (fun a b => a.1 ≠ b.1)
          (List.filter
              (fun e => decide (e.1 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f)))
              q.reasm ++
            [(Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f), r_next)]))
      (hearl0 : r0.earliest.val = minWake (List.take r0.count.val ↑ss0))
      (hact_qr0 :
        ∀ i < r0.count.val,
          ∀ (hilen : i < ss0.val.length),
            (ss0.val[i]'hilen).phase.isActive = true →
              ∃ q,
                (keyOf (ss0.val[i]'hilen).key, q) ∈ qr0 ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 i (ss0.val[i]'hilen) (keyOf (ss0.val[i]'hilen).key) q)
      (hqr_act0 : ∀ (k : Key) (q : Reassembly), (k, q) ∈ qr0 → ∃ i, ActiveSlotFor (hostOf c e4 e6 g4 g6) r0 ss0 bs0 k q i)
      (hmem_rest_iff :
        ∀ (k0 : Key) (q0 : Reassembly),
          k0 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f) →
            ((k0, q0) ∈ qr0 ↔
              (k0, q0) ∈
                List.filter
                  (fun e => decide (e.1 ≠ Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f)))
                  q.reasm)) :
      let k := Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f);
      let qrRest := List.filter (fun e => decide (e.1 ≠ k)) q.reasm;
      let q1 :=
        { q with reasm := qrRest ++ [(k, r_next)] };
      ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ssc : Slice reasm.Slot) (bsc : Slice U8),
        ReasmWf mem r_cur →
          r_cur.count = r0.count →
            r_cur.data_max = r0.data_max →
              r_cur.earliest = r0.earliest →
                mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
                  mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
                    ∀ (hsscl : ssc.length = ss0.length),
                      bsc.length = bs0.length →
                        (∀ (i : ℕ) (hi : i < ssc.val.length), i ≠ atIdx.val →
                            ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
                          (∀ (h : atIdx.val < ssc.val.length),
                              (ssc.val[atIdx.val]'h).phase.isActive = true ∧
                                (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
                                  (ssc.val[atIdx.val]'h).key = key ∧
                                    SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k
                                      r_next) →
                            (∀ (j : ℕ),
                                j ≠ atIdx.val →
                                  ∀ (pos : ℕ),
                                    slotBase r0.data_max.val j ≤ pos →
                                      pos < slotBase r0.data_max.val (j + 1) → (↑bsc)[pos]? = (↑bs0)[pos]?) →
                              ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm := by
  intro k qrRest q1 r_cur ssc bsc hwfc hcntc hdmc hearlc hssc hbsc hsscl hbscl hss_ne hat_p hbs_ot
  have huniq0 := hsl0.keys_distinct
  have hvlc : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  obtain ⟨hact_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc
  refine hrinv0.frame [.part .memory, .part .slots, .part .holding, .table]
    (by reasm_same [hcntc, hdmc, hearlc]) ?_
  reasm_rest
  case wf => exact hwfc
  case pairwise => exact hqr1_pw
  intro ss' bs' hss' hbs'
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

end IpLayerV6
