import IpLayer.Top.OverPaddedReport
import IpLayer.Top.WrongHeader6
import StackProofs.Top.Glue.PollNativeReasmDrop6
import StackProofs.Top.Glue.PollEntryIpTakenHeld
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6ReasmTypes

/-! Evolved IPv6 reassembly completion (`v6.reassembled`) directly on
`IpEvolvedInv` with arbitrary live static routes `r4`/`r6`, producing either:
- `Arrival.Held` with `V6HeldEvolved` (ready for `HeldThen` via `inv_on_free`), or
- `Arrival.Done` with an optional silent `age` step and a `Whole.Step` against
  `hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open IpLayerAcceptance.Runs (OverPadded6)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V6ReassembledEvolved

variable {R MB : Usize}

/-- Native `v6.reassembled` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`. -/
theorem v6_reassembled_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    {taken : TakenAddress} (fits : taken.Fits6 e6)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm)
    {rCfg : HostConfig}
    (hrm : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (current : Bytes) (admitted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) current)
    (currentKey : ∀ source destination ident, k = .v6 source destination ident →
      destination6 current = destination) :
    ∃ a s', V6ReassembledEvolvedPost c e4 e6 r4 r6 g4 g6 s q now atIdx k a s'
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  have hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest :=
    fun k0 r0 hm0 hk0 => hinv6 k0 r0 (List.mem_filter.mp hm0).1 hk0
  have hinv6_st := reasmV6Inv_stored hinv6
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hrm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl; rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hrm.wf hat hnf_sl ss bs hss hbs
  have humut := hmut_post.ok_eq; have hu_val := hmut_post.val_eq
  have hu_len := hmut_post.len_eq; have hbackU := hmut_post.write_back
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  rw [hsl1] at hu_val hu_len; simp only [htot_sl, ↓reduceIte] at hu_val hu_len
  have hk_v6 : ∃ sv dv i, k = .v6 sv dv i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  have hG := hmatch.gathering hgath
  have hreach_eq := hG.reach_eq; have hecn_fold := hG.ecn_eq; have hecn_nmix := hG.ecn_no_mix
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hG.zero_kept z hfin.2.2
  rw [hv6_sl] at hv6_m
  obtain ⟨_, hnext_eq, hfield_eq, hzh_eq, _, hecn_first, _⟩ := hv6_m
  have hzok : V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := (hinv6_st k r hmem hk_v6).1 z hfin.2.2
  have currentHeader : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) z.header := by
    obtain ⟨source, destination, ident, keyed⟩ := hk_v6
    have storedKey := (hinv6_st k r hmem ⟨source, destination, ident, keyed⟩).2.2 z hfin.2.2
      source destination ident keyed
    exact addressed6_same_destination hzok.headerSource admitted (storedKey.trans (currentKey source destination ident keyed).symm)
  have hlg_cast : (IpLayerV4.castOf sl.cast != .unicast) = z.linkGroup := by
    rw [hlg_eq]; cases sl.cast <;> simp [linkOf, IpLayerV4.castOf, bne]
  have hwf_s := hrm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  have hcnt_le := hsl0.count_le; have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf; have hheld_iff := hsl0.held_iff; have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hheld_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hrm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hrm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have hfree_after : ∀ (u' : Slice U8), u'.length = unit.length →
      ∃ r1, reasm.Reassembly.free mem (backU u') atIdx = ok r1 ∧
        ReasmInv mem rCfg r1 qrRest ∧ r1.count = s.reasm.count ∧
          r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding := by
    intro u' hu'l
    obtain ⟨hwf', hslots', hcnt', hdm', hhold', _, _, bs', hbs', hbs'l, _, hother'⟩ := hbackU u' hu'l
    obtain ⟨ss', bs'0, hsl'⟩ := hwf'.memSlices
    have hss' := hsl'.slots_ref; rw [hslots', hss, Result.ok.injEq] at hss'; subst hss'
    have hbs'0 := hsl'.memory_ref; rw [hbs', Result.ok.injEq] at hbs'0; subst hbs'0
    have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backU u').slots = ok ss1 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backU u').memory = ok bs1 ∧
        ∃ (hcnt1 : (backU u').count.val ≤ ss1.length),
          (backU u').count.val * slotBytesNat (backU u').data_max.val ≤ bs1.length ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val),
            SlotWf (backU u').data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val), i ≠ atIdx.val →
            ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = (backU u').holding.val)) ∧
          (∀ (i j : Nat) (hi : i < (backU u').count.val) (hj : j < (backU u').count.val),
            i ≠ j → (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
              (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
          (∀ (i : Nat), i < (backU u').count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches rCfg (backU u').data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < (backU u').count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches rCfg (backU u').data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
      refine ⟨ss, bs', by rw [hslots']; exact hss, hbs', hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
        fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct, ?_, ?_⟩
      · intro i hi hilen hne hact; rw [hcnt'] at hi
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
          intro heq
          exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
            (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
      · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
        refine ⟨i, by rw [hcnt']; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
    obtain ⟨r1, hfp⟩ := reasm_free_other_spec mem rCfg (backU u') qrRest atIdx hwf'.laws
      hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
      (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    exact ⟨r1, hfp.ok_eq, hfp.inv, hfp.count_eq.trans hcnt', hfp.data_max_eq.trans hdm', hfp.holding_eq.trans hhold'⟩
  have hinv_drop : ∀ (r1 : IpReasmV6R R MB),
      ReasmInv mem rCfg r1 qrRest ∧ r1.count = s.reasm.count ∧
        r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding →
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 =>
    hinv.with_reasm_eq r1 qrRest hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2
      (fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1)
      (fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
  let hdrRaw := wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = hdrRaw ++ body := by
    have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
      have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨_, hle⟩
        · exact absurd hu htot_ne
        · exact hle
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simpa [Slice.length] using (show _ ≤ bs.length by omega)
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs, wire_append]
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh_eq; rw [List.length_set] at this; exact this
  have hzh_len : z.header.length = sl.head.val := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    have hhl_r : hdrRaw.length = sl.head.val := by
      have h128 : sl.head.val ≤ 128 := hhd128
      unfold hdrRaw slotHeadBytes; rw [wire_length, List.slice_length]
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simp only [Slice.length] at hsb; omega
    omega
  have h40_u : 40 ≤ unit.length := by have := hzok.head40; omega
  obtain ⟨ecn0, hecn0_ok, hecn0_v, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have hecn0_eq : ecn0.val = byteAt z.header 1 / 16 % 4 := by
    rw [hecn0_v]; unfold ecnField
    have hb1 : byteAt (wire unit.val) 1 = byteAt z.header 1 := by
      rw [hunit_app, ← hzh_eq]; unfold byteAt
      rw [List.getElem?_append_left (by have := hzok.head40; omega),
        List.getElem?_set_ne (by rw [hfield_eq]; rcases hzok.fieldPos with h6 | ⟨h40f, _⟩ <;> omega)]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl, hb1]; rfl
  have hecn0_in : ecn0.val % 4 ∈ r.fragments.map Fragment.ecn := by
    rw [hecn0_eq, Nat.mod_mod]; exact hecn_first
  have hnomix_in : ¬ (0 ∈ r.fragments.map Fragment.ecn ∧ 3 ∈ r.fragments.map Fragment.ecn) := by
    intro ⟨h0, h3⟩
    have hbit0 : (sl.ecn.val).testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : (sl.ecn.val).testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        have h9j : (9 : Nat).testBit (j + 4) = false := by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
        simp [h9j]
    exact hecn_nmix h9
  obtain ⟨code, hcode_ok, hcode_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn ecn0 hecn_fold hecn0_in hnomix_in
  by_cases hfit65 : unit.length - 40 ≤ 65535
  · obtain ⟨unit1, hrej⟩ :=
      ipv6_rejoin_eq_rebuildEcn6_static unit sl.field sl.next code hdrRaw body z hunit_app hzh_eq hfield_eq
        hzok.head40 hzok.fieldPos hcode_rfc.1 hfit65
    have hrej_ok := hrej.rejoin_ok; have hlen1 := hrej.length; have hfull_eq := hrej.wire_eq
    have hpl1 := hrej.payload_length
    have haddr1 : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) := by
      unfold Addressed6 at currentHeader ⊢; rw [hrej.source, hrej.destination]; exact currentHeader
    have hnot_tl : ¬ r.TooLong := by
      rintro ⟨z', hz', hgt⟩
      rw [hfin.2.2, Option.some.injEq] at hz'; subst hz'
      have hreach_le : sl.reach.val ≤ sl.total.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨hge, _⟩
        · exact absurd hu htot_ne
        · exact hge
      have hreach_eq' : sl.reach.val = r.reach := hreach_eq
      have : unit.length = sl.head.val + sl.total.val := hu_len
      have := hzok.head40; omega
    let r_mut := backU unit1
    obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ := hbackU unit1 hlen1
    obtain ⟨ou, hheld_op, hheld_post⟩ := v6_held_taking hinv.cfgOk fits sl.cast unit1 haddr1
    have hprefix : v6.reassembled mem s now atIdx =
        (if core.option.Option.is_some ou then do
           let r1 ← reasm.Reassembly.hold mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Held, { s with reasm := r1 })
         else do
           let r1 ← fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit1
           let h ← match r1 with
             | .Ok h1 =>
               match h1.tail with
               | .Upper i1 icmp_at =>
                 match i1 with
                 | UScalar.mk (58#8) => v6.echo_whole mem s.host now h1 icmp_at unit1
                 | _ => ok s.host
               | .Ipsec _ _ => ok s.host
               | .NoNext _ => ok s.host
               | .Fragment _ => ok s.host
             | .Err refusal => do
               let o1 ← v6.problem_of refusal
               match o1 with
               | none => ok s.host
               | some problem => v6.parameter mem s.host now sl.cast unit1 problem
           let r2 ← reasm.Reassembly.free mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Done, { s with host := h, reasm := r2 })) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if true = true then _ else _) = _; simp only [↓reduceIte]
      exact v6_step_bind hunit_m (v6_step_bind hheld_op rfl)
    cases ou with
    | some u =>
      have hother_hold : ∀ ss1 bs1,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
          (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
          (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
        intro ss1 bs1 hss1 hbs1
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun _ => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
        · intro i hi hilen hne hact; rw [hcnt_m] at hi
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
          have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
            intro heq
            exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
              (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
          refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
        · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
          obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
          have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
          refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
      obtain ⟨r1, hhold_post⟩ := reasm_hold_other_spec mem rCfg r_mut qrRest atIdx k hwf_m
        (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_hold
      have hhold_op := hhold_post.ok_eq; have hheldInv1 := hhold_post.held_inv
      have hcnt1 := hhold_post.count_eq; have hdm1 := hhold_post.data_max_eq
      have hrun : v6.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_op, bind_ok]
      have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
        have := hhold_post.held_eq.trans hunit_m
        have hhi_eq : r1.holding = atIdx := hheldInv1.holdingEq
        have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
        unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
      have hslot_v6 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
          ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V6 ∧
            (ss1.val[atIdx.val]'h).cast = sl.cast := by
        intro ss1 hss1
        obtain ⟨ss1', _, hsl1'⟩ := hheldInv1.wf.memSlices
        have hss1' := hsl1'.slots_ref; have hcnt1_le := hsl1'.count_le
        rw [hss1, Result.ok.injEq] at hss1'; subst hss1'
        have hvl_r1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hcnt1_le; rw [hcnt1, hcnt_m] at hcnt1_le; omega
        obtain ⟨hk_eq, hc_eq⟩ := hhold_post.slot_kept ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
        exact ⟨hvl_r1, by rw [hk_eq]; exact hv6_sl, hc_eq⟩
      have hheld_post' :
          (∃ pr rec6,
            Recv6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) (.transport pr rec6) ∧
            (¬ ∃ pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) 58 pos) ∧
            ReadUp6 u (.upward (.transport pr rec6)) ∧
            (∀ pr' dg', u = .Upward (.Transport pr' dg') →
              wire dg'.packet.val = wire unit1.val ∧ dg'.link = sl.cast ∧ limit6 (wire unit1.val) ≤ U32.max)) ∨
          (∃ pos out pr x,
            Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) 58 pos ∧
            RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) out true ∧
            ReadUp6 u (.upward out) ∧
            (∀ (q0 : Whole.State) now st sent6 sent6Frag,
              Answer6 (q0.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now st sent6 sent6Frag (wire unit1.val) pos
                (.toUpperLayer pr x) [] sent6Frag st true q0.pmtu6Slots) ∧
            Icmp6Reads (wire unit1.val) pos x) := by
        rcases hheld_post with ⟨pr, rec6, hrv, hn58, hru, htr_u⟩ | hright
        · have hrv' : Recv6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) (.transport pr rec6) := by
            cases hc : sl.cast <;> simpa [hc, IpLayerV4.castOf, bne, BEq.beq] using hrv
          refine Or.inl ⟨pr, rec6, hrv', hn58, hru, fun pr' dg' heq => ?_⟩
          obtain ⟨hpw, hlk, hlim32⟩ := htr_u pr' dg' heq
          have hlim_eq_len : limit6 (wire unit1.val) = (wire unit1.val).length := by
            have h40_u : 40 ≤ (wire unit1.val).length := by
              rw [wire_length]; show 40 ≤ unit1.length; rw [hlen1]
              have := congrArg List.length hunit_app; rw [wire_length, List.length_append] at this
              have := hzok.head40; show 40 ≤ unit.val.length; omega
            have hpl_u : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by rw [hpl1, wire_length]
            have hpl_pos_or_0 : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
              unfold v6PacketPayloadLength
              by_cases h0 : v6PayloadLength (wire unit1.val) = 0
              · rw [v6_if_t h0]; have hlen40 : (wire unit1.val).length = 40 := by omega
                have hj_none : v6ValidJumboField (wire unit1.val) = none := by
                  unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
                rw [hj_none]; simp [hlen40]
              · rw [v6_if_f h0, hpl_u]
            unfold limit6 payloadLength6; rw [hpl_pos_or_0]; omega
          exact ⟨by rw [hpw, hlim_eq_len, List.take_length], hlk, hlim32⟩
        · exact Or.inr hright
      refine ⟨.Held, { s with reasm := r1 },
        { reassembled_ok := hrun, core := hostSameCore_refl s.host
          routes4 := rfl, routes6 := rfl, last6_until := rfl, outcome := Or.inl ⟨rfl, ⟨?_⟩⟩ }⟩
      exact
        { rCfg := rCfg
          idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := code.val,
          cast := sl.cast, unit := unit1, u := u,
          heldInv := hheldInv1, idxLt := by rw [hcnt1, hcnt_m]; exact hat,
          holdingEq := hheldInv1.holdingEq, slotV6 := hslot_v6, unitOk := hunit1_r1, heldOk := hheld_op,
          memQ := hmem, heldEq := rfl, kV6 := hk_v6, notAbandoned := hr_nab, notTooLong := hnot_tl,
          finished := hfin, reasmBody := hreasm, reasmEcn := hcode_rfc, fullEq := hfull_eq,
          linkEq := hlg_cast, outcome := hheld_post',
          inv_on_free := fun r_f hrf hcf hdf hhf => by
            have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
            rw [hq0]
            exact hinv_drop r_f ⟨hrf, hcf.trans (hcnt1.trans hcnt_m), hdf.trans (hdm1.trans hdm_m),
              hhf.trans ((hcf.trans (hcnt1.trans hcnt_m)).trans hinv.holdNone.symm)⟩,
          reasm6Inv := hinv6_rest }
    | none =>
      obtain ⟨r2, hfree, hr2⟩ := hfree_after unit1 hlen1
      have hlim_u1_le32 : limit6 (wire unit1.val) ≤ U32.max := by
        have h40_u1 : 40 ≤ (wire unit1.val).length := by rw [wire_length]; show 40 ≤ unit1.length; omega
        have hpl_u1 : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by rw [hpl1, wire_length]
        have hpl_pkt : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
          unfold v6PacketPayloadLength
          by_cases h0 : v6PayloadLength (wire unit1.val) = 0
          · rw [v6_if_t h0]; have hlen40 : (wire unit1.val).length = 40 := by omega
            have hj_none : v6ValidJumboField (wire unit1.val) = none := by
              unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
            rw [hj_none]; simp [hlen40]
          · rw [v6_if_f h0, hpl_u1]
        have hlim_eq : limit6 (wire unit1.val) = unit1.length := by
          have hu1l : unit1.val.length = unit1.length := rfl
          unfold limit6 payloadLength6; rw [hpl_pkt, wire_length, hu1l]; omega
        have h32 : (65575 : Nat) ≤ U32.max := by scalar_tac
        omega
      obtain ⟨hrecv6_none, hicmp6_none⟩ := hheld_post hlim_u1_le32
      have hcomp6_at {h' : StackHost R MB}
          (core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 })
          (sameRoutes4 : h'.routes4 = s.host.routes4)
          (sameRoutes6 : h'.routes6 = s.host.routes6) (sameUntil : h'.last6_until = s.host.last6_until)
          (hinv' : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h', reasm := r2 } { q with reasm := qrRest }) :
          (¬ ∃ pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) 58 pos) →
          SilentEnd6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) q.loopback (wire unit1.val) →
          v6.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r2 }) →
          ∃ a s', V6ReassembledEvolvedPost c e4 e6 r4 r6 g4 g6 s q now atIdx k a s'
            (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
        intro hno58 hsilent hrun
        have hstep_c6 : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q
            (.completeReasm6 k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) .none) { q with reasm := qrRest } :=
          ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
            hfull_eq, hlg_cast, hrecv6_none, hno58, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
        exact ⟨.Done, { s with host := h', reasm := r2 },
          { reassembled_ok := hrun, core := core
            routes4 := sameRoutes4, routes6 := sameRoutes6, last6_until := sameUntil
            outcome := Or.inr ⟨rfl, [], _, .completeReasm6 k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) .none,
              none, { q with reasm := qrRest }, AgedRun6.nil,
              { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
                takes := IpLayerRuns.step_completeReasm6_held hinv.heldNone hstep_c6
                below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inl rfl
                time_if_routed := fun h => absurd rfl h, inv := hinv'
                table := hinv6_rest, sent4_eq := rfl
                silent := fun _ _ _ same => by cases same; exact hsilent }⟩ }⟩
      have hcomp6_none := hcomp6_at (h' := s.host) (hostSameCore_refl s.host) rfl rfl rfl (hinv_drop r2 hr2)
      obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit1)
      cases dec with
      | Ok h1 =>
        obtain ⟨m1, hmean1, hmtail1, hend1_eq, hsrc1_eq, hdst1_eq, hlim1⟩ := hdec_spec
        have hcond1 : (wire unit1.val).length ≥ 40 ∧ (wire unit1.val).length ≥ 40 + v6PacketPayloadLength (wire unit1.val) ∧
            v6Version (wire unit1.val) = 6 := by
          unfold ipv6Meaning at hmean1; by_contra hc
          have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6) := hc
          rw [v6_if_f hneg] at hmean1; cases hmean1
        have hno_mj1 : ¬ (v6PayloadLength (wire unit1.val) = 0 ∧ v6NextHeader (wire unit1.val) = nhHopByHop ∧
            v6ValidJumboField (wire unit1.val) = none) := by
          intro hmj
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 0 ∧
              v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = nhHopByHop ∧
              v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = none := hmj
          unfold ipv6Meaning ipv6Walk at hmean1; rw [v6_if_t hcond', v6_if_t hmj'] at hmean1
          by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length < 42
          · rw [v6_if_t h42] at hmean1; cases hmean1
          · rw [v6_if_f h42] at hmean1
            by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length <
                48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41
            · rw [v6_if_t h48] at hmean1; cases hmean1
            · rw [v6_if_f h48] at hmean1; dsimp only at hmean1
              cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                  true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 42
                  (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41))).stop <;>
                (rw [hws] at hmean1; cases hmean1)
        have hcw1_eq : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok m1.tail := by
          unfold ipv6Meaning at hmean1
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          rw [v6_if_t hcond'] at hmean1
          cases hw : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with
          | error _ =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; cases hmean1
          | ok t =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; simp only [Option.some.injEq] at hmean1; rw [← hmean1]
        have hto_wf1 := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit1.val) hcond1.2.1 hno_mj1 hcond1.1 hcond1.2.2 hlim1
        rw [← walkFrom_taking (taken := taken)] at hto_wf1
        cases htl1 : h1.tail with
        | Ipsec pr_i at_i =>
          obtain ⟨h5051, hwk⟩ := hto_wf1.ipsec pr_i.val at_i.val (by rw [hcw1_eq, hmtail1, htl1])
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega)
            (.inr (.inl ⟨pr_i.val, at_i.val, by rw [hcw1_eq, hmtail1, htl1]⟩)) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | NoNext at_n =>
          have hwk := hto_wf1.no_next at_n.val (by rw [hcw1_eq, hmtail1, htl1])
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw)
            (.inl (.inr (.inr (.inr (.inr (.inl hwk)))))) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Fragment at_f =>
          obtain ⟨_, _, hwk⟩ := hto_wf1.fragment (at_f.val + 8) (by rw [hcw1_eq, hmtail1, htl1])
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw)
            (.inr (.inr (.inr ⟨_, _, hwk⟩))) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Upper pr1 at1 =>
          have hcw1 : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.upper pr1.val at1.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          have hwf1 := hto_wf1.upper pr1.val at1.val hcw1
          by_cases h58 : pr1 = 58#u8
          · subst h58
            have hacc1 : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) 58 at1.val := ⟨⟨hcond1.1, hcond1.2.2, hcond1.2.1⟩, haddr1, hwf1⟩
            have hcu1 := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire unit1.val))
              (v6PayloadLength (wire unit1.val)) (v6Payload (wire unit1.val)) (v6NextHeader (wire unit1.val)) 6 40 true
              58 at1.val (by unfold ipv6Walk at hcw1; rw [v6_if_f hno_mj1] at hcw1; exact hcw1)
            have h40_at1 : 40 ≤ at1.val := (chainUpperAt_bounds _ _ _ _ _ hcu1).1
            have hend1_le : h1.end.val ≤ unit1.length := by rw [hend1_eq]; simpa [wire, wire_length] using hcond1.2.1
            have hle1 : at1.val ≤ h1.end.val := by
              have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu1).2
              have hwl : (wire unit1.val).length = unit1.val.length := wire_length unit1.val
              have hpl_l : (v6Payload (wire unit1.val)).length = v6PacketPayloadLength (wire unit1.val) := by
                unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
              have hu1l : unit1.val.length = unit1.length := rfl
              rw [hend1_eq]; show at1.val ≤ 40 + v6PacketPayloadLength (wire unit1.val); omega
            have hend1_32 : h1.end.val ≤ U32.max := by
              have : (65575 : Nat) ≤ U32.max := by clear * -; scalar_tac
              omega
            obtain ⟨keep4, keep6, qa, hage_step, hage_inv, hqa⟩ :=
              hinv.age_step now.val (by rw [hnow_eq]; exact hinv.agedLe) (le_of_eq hnow_eq)
            obtain ⟨p4, pp, hp4, hpp⟩ : ∃ p4 pp, qa.pmtu4 = p4 ∧ qa.paths.paths = pp := ⟨_, _, rfl, rfl⟩
            rw [hp4, hpp] at hqa; subst hqa
            have hagedRun : SilentRun6 c e4 e6 g4 g6 now.val { q with held := some k } [.age now.val keep4 keep6]
                { q with pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val, held := some k } :=
              { runs := by
                  simpa using Machines.Rfc.Runs.snoc (init := fun x => x = { q with held := some k }) (.nil rfl)
                    (IpLayerAge.age_step_held ⟨keep4, keep6, rfl⟩ (some k) hage_step)
                silent := fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨keep4, keep6, rfl⟩⟩
                state_eq := rfl }
            have hinv_a : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r2 }
                { q with pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val, reasm := qrRest } :=
              hage_inv.with_reasm_eq r2 qrRest hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2
                (fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1)
                (fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
            obtain ⟨h', paths', drops, rest, hew⟩ :=
              v6_echo_whole_taking { s with reasm := r2 }
                { q with pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val, reasm := qrRest } now
                hinv_a hnow_eq hnow_eq h1 at1 unit1 (by omega) h40_at1 hle1 hend1_le hend1_32 hend1_eq hsrc1_eq hdst1_eq haddr1
                (hicmp6_none at1.val hacc1)
            have hrun_ew : v6.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r2 }) := by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hdec_ok, bind_ok, htl1, r_mut, hfree]
              exact v6_step_bind hew.echo_whole_ok rfl
            have hheldA : ({ q with owed := rest, pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val } : Whole.State).held = none := hinv.heldNone
            rcases hew.outcome with ⟨act, owe, sg6, hans⟩ | ⟨hfull, _, roomFull, hinv', echo⟩
            · have hstep_ic : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) ipChoices
                  { q with owed := rest, pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val }
                  (.completeReasmIcmp6 now.val k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) .none act owe)
                  { q with pmtu4 := p4, paths := paths', aged := now.val, owed := rest ++ owe, reasm := qrRest } :=
                ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                  hfull_eq, hlg_cast,
                  (by cases act with | toUpperLayer _ _ => exact recvIcmp6_hostConfigWithStatic _ _ _ _ _ _ hans.upward | _ => rfl),
                  at1.val, paths', q.sent6Frag, accepted6_hostConfigWithStatic _ _ _ _ _ _ hacc1, hans.answer,
                  by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
              exact ⟨.Done, { s with host := h', reasm := r2 },
                { reassembled_ok := hrun_ew, core := hew.core
                  routes4 := hew.routes4, routes6 := hew.routes6, last6_until := hew.last6_until
                  outcome := Or.inr ⟨rfl, _, _,
                    .completeReasmIcmp6 now.val k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) .none act owe, sg6, _,
                    hagedRun.with_room (hew.stale.frame id) fun no => no,
                    { not_reconfig := (by intro hr; cases hr)
                      route_ok := fun gw hgw => by rw [hnow_eq]; exact hans.route_ok gw hgw
                      takes := IpLayerRuns.step_completeReasmIcmp6_held hheldA hstep_ic
                      below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr rfl
                      time_if_routed := fun _ => rfl, inv := hans.inv, table := hinv6_rest, sent4_eq := rfl
                      replied := fun _ _ _ _ _ _ _ position same accepted => by
                        cases same
                        obtain rfl : position = at1.val := by
                          have there_ := accepted.2.2; rw [hacc1.2.2] at there_; injection there_ with _ place; exact place.symm
                        have made := hans.reply _ rfl
                        rw [← hnow_eq] at made
                        have kept := hostSameCore_redirOf hew.core
                        rw [show redirOf h' = redirOf s.host from kept]
                        exact ⟨rfl, made⟩
                      quiet := fun _ _ _ _ _ _ position same accepted => by
                        cases same
                        obtain rfl : position = at1.val := by
                          have there_ := accepted.2.2; rw [hacc1.2.2] at there_; injection there_ with _ place; exact place.symm
                        exact hans.silent rfl }⟩ }⟩
            · have hstep_full : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices
                  { q with owed := rest, pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val } (.dropReasm6 k)
                  { q with owed := rest, pmtu4 := p4, paths := { q.paths with paths := pp }, aged := now.val, reasm := qrRest } :=
                StepDropReasm6Facts.step_of hmem hk_v6
                  ⟨.finished {
                    length := sl.total.val, zero := z, finished := hfin,
                    reason := Or.inr ⟨{
                      body := body, code := code.val, queue_full := hfull,
                      reassembles := hreasm, ecn := hcode_rfc,
                      needs_reply := Or.inl ⟨at1.val, by rw [← hfull_eq]; exact hacc1⟩ }⟩ }⟩
                  (by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
              exact ⟨.Done, { s with host := h', reasm := r2 },
                { reassembled_ok := hrun_ew, core := hew.core
                  routes4 := hew.routes4, routes6 := hew.routes6, last6_until := hew.last6_until
                  outcome := Or.inr ⟨rfl, _, _, .dropReasm6 k, none, _,
                    hagedRun.with_room (roomFull.frame id) fun _ => trivial,
                    { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
                      takes := IpLayerRuns.step_dropReasm6_held hheldA hstep_full
                      below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inl rfl
                      time_if_routed := fun h => absurd rfl h, inv := hinv', table := hinv6_rest, sent4_eq := rfl
                      dropped := fun _ same => by
                        cases same
                        exact ⟨r, hmem, reasmDrop6_unroomed hfin hreasm hcode_rfc hfull_eq hfull
                          (.inl ⟨at1.val, hacc1.2.2, hacc1.1, echo⟩)⟩ }⟩ }⟩
          · exact absurd (upper6_for_transport hcw1 ⟨⟨hcond1.1, hcond1.2.2, hcond1.2.1⟩, haddr1, hwf1⟩
              (fun same => h58 (UScalar.eq_of_val_eq same))) hrecv6_none
      | Err refusal =>
        obtain ⟨op, hop_ok, hop_spec⟩ : ∃ op, v6.problem_of refusal = ok op ∧
            match op with
            | none => ∀ err, Ipv6Walk.spec6 refusal = some err → err = .truncated ∨ err = .badVersion ∨
                (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent
            | some prob =>
              ∃ err, Ipv6Walk.spec6 refusal = some err ∧
                prob.code.val ≤ 3 ∧
                err.report = .parameterProblem prob.code.val prob.pointer.val ∧
                (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :=
          ⟨_, IpEffect.problem_of_eq refusal, problemOf_report refusal⟩
        cases op with
        | none =>
          have hno58_err : ¬ ∃ pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val) 58 pos := by
            rintro ⟨pos, ha⟩
            rcases reasm_not_acc_of_decode_err c e4 (withTaken6 e6 taken) g4 g6 (wire unit1.val) refusal
                (by cases refusal <;> exact hdec_spec) 58 pos ((accepted6_withTaken6 haddr1 rfl).2 ha) with h | h <;> omega
          have hrun_q : v6.reassembled mem s now atIdx = ok (.Done, { s with host := s.host, reasm := r2 }) := by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, r_mut, hfree]
          rcases quiet_end6 q.loopback hdec_ok hop_spec haddr1 with hsilent | ⟨err, refused, allowed⟩
          · exact hcomp6_none hno58_err hsilent hrun_q
          have hstep_cr : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none)
              (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none) ipChoices q
              (.completeReasmReject6 now.val k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast)
                err none) { q with reasm := qrRest } :=
            ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc, hfull_eq, hlg_cast,
              .inl (reject6_without_message haddr1 refused.stops.1 allowed hinv.limit (hnow_eq ▸ hinv.limitLeNow)),
              by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, qrRest, hhn]⟩
          exact ⟨.Done, { s with host := s.host, reasm := r2 },
            { reassembled_ok := hrun_q, core := hostSameCore_refl s.host
              routes4 := rfl, routes6 := rfl, last6_until := rfl
              outcome := Or.inr ⟨rfl, [], _, _, none, { q with reasm := qrRest }, AgedRun6.nil,
                { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
                  takes := takenStep_completeReasmReject6_held hinv.heldNone hstep_cr
                  below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr rfl
                  time_if_routed := fun h => absurd rfl h, inv := hinv_drop r2 hr2
                  table := hinv6_rest, sent4_eq := rfl
                  refused := fun _ _ _ _ _ _ same => by cases same; exact ⟨refused, nofun⟩ }⟩ }⟩
        | some prob =>
          obtain ⟨err, hspec_eq, hcle, hrep_eq, hgrp_iff⟩ := hop_spec
          have herr_c : Ipv6HasError Ipv6Walk.C (wire unit1.val) err := by
            cases refusal with
            | OptionLimit _ => simp [Ipv6Walk.spec6] at hspec_eq
            | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
            | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
            | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
            | IpsecMalformed _ | JumboMalformed _ =>
              simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec_eq
              subst hspec_eq; exact hdec_spec
          have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire unit1.val) err :=
            (ipv6HasError_hostOf c e4 e6 g4 g6 (wire unit1.val) err).mpr herr_c
          have hv6_u1 : v6Version (wire unit1.val) = 6 := by
            rw [hfull_eq]; unfold rebuildEcn6 rebuild v6Version byteAt
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_append_left (by have := hzok.head40; omega)]
            exact hzok.headerV6
          obtain ⟨h', hpar_ok, hcore', hr4', hr6', hl6u', hpar_res⟩ :=
            v6_parameter_from { s with reasm := r2 } { q with reasm := qrRest } now sl.cast unit1 prob
              err (hinv_drop r2 hr2) hnow_eq (by omega) hv6_u1 haddr1 herr_host hcle hrep_eq hgrp_iff
          have hrun_par : v6.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r2 }) := by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, r_mut]
            exact v6_step_bind hpar_ok (v6_step_bind hfree rfl)
          rcases hpar_res with ⟨owe, sg6, q', hroute_p, hstep_p, hinv', hframe⟩ | ⟨rfl, hfull⟩
          · obtain ⟨hrej_or, hq'_eq⟩ := hstep_p
            by_cases silent : OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit1.val)
            · obtain rfl : owe = none := reject6_unowed hrej_or
                (unknownOption6 hdec_ok hspec_eq (stops6_of_decode hspec_eq herr_host hrep_eq) silent)
                fun _ _ same => by cases hrep_eq.symm.trans same; scalar_tac
              have idle : q' = { q with reasm := qrRest } := by rw [hq'_eq]; simp [Whole.State.owe]
              refine hcomp6_at (h' := h') (hostSameCore_pmtu hcore') hr4' hr6' hl6u' (idle ▸ hinv') ?_
                (.inl (.inr (.inr (.inr (.inl silent))))) hrun_par
              rintro ⟨_, -, -, ends⟩
              rcases OverPadded6.not_read silent with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
            have hstep_cr : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6)
                (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
                (.completeReasmReject6 now.val k (wire unit1.val) (IpLayerV4.castOf sl.cast != .unicast) err owe) q' := by
              refine ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                hfull_eq, hlg_cast, hrej_or, ?_⟩
              rw [hq'_eq]; have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, qrRest, hhn]
            exact ⟨.Done, { s with host := h', reasm := r2 },
              { reassembled_ok := hrun_par, core := hostSameCore_pmtu hcore'
                routes4 := hr4', routes6 := hr6', last6_until := hl6u'
                outcome := Or.inr ⟨rfl, [], _, .completeReasmReject6 now.val k (wire unit1.val)
                    (IpLayerV4.castOf sl.cast != .unicast) err owe, sg6, q', AgedRun6.nil,
                  { not_reconfig := (by intro hr; cases hr)
                    route_ok := fun gw hgw => by rw [hnow_eq]; exact hroute_p gw hgw
                    takes := takenStep_completeReasmReject6_held hinv.heldNone hstep_cr
                    below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr rfl
                    time_if_routed := fun _ => rfl, inv := hinv'
                    table := by rw [hq'_eq]; exact hinv6_rest, sent4_eq := by rw [hq'_eq]; rfl
                    refused := fun _ _ _ _ _ _ same => by
                      cases same
                      refine ⟨refused6_of_decode hdec_ok hspec_eq hrep_eq haddr1 silent,
                        fun f some_ => ?_⟩
                      have kept := hostSameCore_redirOf hcore'
                      rw [show redirOf h' = redirOf s.host from kept, hnow_eq]
                      exact hframe f some_ }⟩ }⟩
          · have hq_ne : q.ring ≤ q.owed.length := by
              have h1 := hinv.ringFrozen; have h2 := hinv.owed.frames_len; dsimp only at h1 h2 hfull ⊢; omega
            have hstep_full : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
              StepDropReasm6Facts.step_of hmem hk_v6
                ⟨.finished {
                  length := sl.total.val, zero := z, finished := hfin,
                  reason := Or.inr ⟨{
                    body := body, code := code.val, queue_full := hq_ne,
                    reassembles := hreasm, ecn := hcode_rfc,
                    needs_reply := Or.inr ⟨err, by rw [← hfull_eq]; exact herr_host⟩ }⟩ }⟩
                (by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
            exact ⟨.Done, { s with host := s.host, reasm := r2 },
              { reassembled_ok := hrun_par, core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u'
                outcome := Or.inr ⟨rfl, [], _, .dropReasm6 k, none, { q with reasm := qrRest },
                  AgedRun6.nil fun refused => refused.2 ⟨r, sl.total.val, z, body, code.val, _, hmem, hfin, hreasm, hcode_rfc,
                    by rw [← hfull_eq]; exact herr_host⟩,
                  { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
                    takes := IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_full
                    below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inl rfl
                    time_if_routed := fun h => absurd rfl h, inv := hinv_drop r2 hr2
                    table := hinv6_rest, sent4_eq := rfl
                    dropped := fun _ same => by
                      cases same
                      exact ⟨r, hmem, reasmDrop6_unroomed hfin hreasm hcode_rfc hfull_eq hq_ne
                        (.inr ⟨_, stops6_of_decode hspec_eq herr_host hrep_eq⟩)⟩ }⟩ }⟩
  · obtain ⟨⟨rb, unit1⟩, hrej_ok, hrb_iff, hrb_f, _⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit sl.field sl.next code)
    have hrb_false : rb = false := by cases rb with | false => rfl | true => exfalso; exact hfit65 (hrb_iff.mp rfl).2.1
    subst hrb_false
    have hu1_eq : unit1 = unit := hrb_f rfl; subst unit1
    obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
    have hrun : v6.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact v6_step_bind hfree rfl
    have hgt65 : z.header.length - 40 + sl.total.val > 65535 := by
      have : unit.length = sl.head.val + sl.total.val := hu_len; have := hzok.head40; omega
    have hstep_ov6 : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
      StepDropReasm6Facts.step_of hmem hk_v6
        ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inl ⟨rfl, hgt65⟩ }⟩
        (by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
    exact ⟨.Done, { s with reasm := r1 },
      { reassembled_ok := hrun, core := hostSameCore_refl s.host
        routes4 := rfl, routes6 := rfl, last6_until := rfl
        outcome := Or.inr ⟨rfl, [], _, .dropReasm6 k, none, { q with reasm := qrRest },
          AgedRun6.nil (IpLayerFrontFitting.not_ringRefuses_drop6 hmem hk_v6 fun _ =>
            ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inl ⟨rfl, hgt65⟩ }⟩),
          { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
            takes := IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_ov6
            below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inl rfl
            time_if_routed := fun h => absurd rfl h, inv := hinv_drop r1 hr1
            table := hinv6_rest, sent4_eq := rfl
            dropped := fun _ same => by
              cases same; exact ⟨r, hmem, .inr (.inr ⟨_, z, hfin, .inl hgt65⟩)⟩ }⟩ }⟩


/-- The same with nothing taken in. -/
theorem v6_reassembled_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm)
    {rCfg : HostConfig}
    (hrm : ReasmInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (current : Bytes) (admitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (currentKey : ∀ source destination ident, k = .v6 source destination ident →
      destination6 current = destination) :
    ∃ a s', V6ReassembledEvolvedPost c e4 e6 r4 r6 g4 g6 s q now atIdx k a s' := by
  have law := v6_reassembled_taking s q (TakenAddress.fits6_none e6) hinv hinv6 now hnow_eq atIdx hat ss bs hss hbs
    hvl hgath hv6_sl k r z hmem hrm hmatch htot_ne hfin hreasm current
    (by rw [hostConfigTaking_none]; exact admitted) currentKey
  rwa [hostConfigTaking_none] at law

end V6ReassembledEvolved

#print axioms v6_reassembled_taking
#print axioms v6_reassembled_evolved

end StackGlue.Poll
