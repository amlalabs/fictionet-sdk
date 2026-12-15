import StackProofs.Top.Glue.PollEntryIpConfiguredReasmV4
import IpLayer.Lemmas.V4.Reasm.V4Reassembled

/-! Configured IPv4 reassembly completion (`v4.reassembled`) directly on
`IpConfiguredInv` with live static routes (`r4`, `r6`), retained legacy IPv4
owed frames, and retained legacy IPv4 reassemblies. Handles both:
- upward-deliverable transport / ICMP-error completions (returning `.Held`
  with `V4HeldConfigured`), and
- local ICMPv4 Echo / Redirect or discarded completions (freeing slot `atIdx`,
  handling Echo/Redirect over live `r4`, and keeping all other slots and owed
  frames intact). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4ReassembledConfigured

variable {R MB : Usize}

private abbrev IpHostC4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Postcondition of native `v4.reassembled` on a completed IPv4 reassembly
slot in `IpConfiguredInv` with live `r4`. -/
structure V4ReassembledConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (atIdx : Usize) (k : FictionetSpec.Ip.Host.Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop where
  run : v4.reassembled (StackEffect.Tx.ipMem R MB) s now atIdx = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome :
    (a = .Held ∧ Nonempty (V4HeldConfigured c e4 e6 r4 r6 g4 g6 s' { q with held := some k })) ∨
    (a = .Done ∧ ∃ q',
      q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k)) ∧
      q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧ q'.held = none ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' q')

/-- Native `v4.reassembled` directly on `IpConfiguredInv` with live `r4`,
preserving all non-completed reassembly slots (including legacy IPv4 and live
IPv6 slots) and all retained owed frames. -/
theorem v4_reassembled_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hredir_gw : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    {reasmCfg : HostConfig}
    (hto : ∀ k0, timeout reasmCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm)
    (now : U64) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly) (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches reasmCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', V4ReassembledConfiguredPost c e4 e6 r4 r6 g4 g6 s q now atIdx k a s' := by
  let mem := StackEffect.Tx.ipMem R MB
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl
  rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hu_val := hmut_post.val_eq; have hu_len := hmut_post.len_eq
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  rw [hsl1] at hu_val hu_len
  simp only [show sl.total ≠ reasm.UNKNOWN from htot_ne, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  have hecn_fold : sl.ecn.val = List.foldl (fun acc c => acc ||| 2 ^ c) 0 (r.fragments.map Fragment.ecn) := hG.ecn_eq
  have hecn_nmix : sl.ecn.val &&& 9 ≠ 9 := hG.ecn_no_mix
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hfin.2.2
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change 20 ≤ sl.head.val at h20
  change sl.head.val ≤ 60 at h60
  have hwf_s := hreasm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hreasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hreasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
    rcases (hsl0.slot_wf atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      with unknown | ⟨_, fits⟩
    · exact absurd unknown htot_ne
    · exact fits
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hsl0.memory_fit
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
      unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  have hunit_app : wire unit.val = z.header ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    change min (bs.val.length - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val))
      (slotBase s.reasm.data_max.val atIdx.val + 128 - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val)) = z.header.length at this
    omega
  have hbody_len : body.length = sl.total.val := hreasm_body.1
  have hwire_len : z.header.length + sl.total.val ≤ 65535 := by have := hwf_s.dataMaxBound; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
    have hba1 : byteAt z.header 1 = b1.val := by
      have h1 : byteAt (wire unit.val) 1 = b1.val := by
        rw [hb1v]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
      rw [← h1, hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
    rw [← hba1]; exact hecn_first
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hecn_fold hfirst_in (by
    intro ⟨h0, h3⟩
    have hbit0 : sl.ecn.val.testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : sl.ecn.val.testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    exact hecn_nmix h9)
  obtain ⟨unit1, hrejoin⟩ := ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body
    hunit_app hzh_len h20 h60 (by omega) hecn_rfc.1
  have hfull_eq := hrejoin.bytes; rw [hbody_len] at hfull_eq
  have hfit_lim : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  let r_mut := backU unit1
  obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
    hmut_post.write_back unit1 hrejoin.length_eq
  obtain ⟨ou, hheld_op, hheld_post⟩ := v4_held_spec mem c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.anyIpOff
    s4 hs4 hs4le hs4eq hinv.groups4Len hinv.groups4Take sl.cast unit1 hrejoin.whole
  have hprefix := IpEffect.reassembled_eq mem s now atIdx hslot hmut_post.ok_eq hb1 hecn_op hrejoin.run
    (r_mut := r_mut) rfl hunit_m hheld_op
  have hother_match : ∀ ss1 bs1,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
      (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
      (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
        (ss1.val[i]'hilen).phase.isActive = true →
          ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
            SlotMatches reasmCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) (keyOf (ss1.val[i]'hilen).key) q0) ∧
      (∀ k0 q0, (k0, q0) ∈ qrRest →
        ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
          (ss1.val[i]'hilen).phase.isActive = true ∧
          SlotMatches reasmCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
    intro ss1 bs1 hss1 hbs1
    rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
    rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨fun _ => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
    · intro i hi hilen hne hact; rw [hcnt_m] at hi
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
      have hkne : keyOf (ss.val[i]'hilen).key ≠ k := fun heq =>
        hsl0.keys_distinct i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
          (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
      refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
    · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
      obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
      have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
      refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
  cases ou with
  | some u =>
    have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
      unfold datagram4; have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
      rw [hrejoin.total_len, ← hwl, List.take_length]
    obtain ⟨r1, hhold_post⟩ := reasm_hold_other_spec mem reasmCfg r_mut qrRest atIdx k hwf_m
      (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_match
    have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_post.ok_eq, bind_ok]
    have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
      have := hhold_post.held_eq.trans hunit_m
      have hhi_eq : r1.holding = atIdx := hhold_post.held_inv.holdingEq
      have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hhold_post.count_eq, hcnt_m]; scalar_tac
      unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
    have hslot_v4 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V4 ∧
          (ss1.val[atIdx.val]'h).cast = sl.cast := by
      intro ss1 hss1
      obtain ⟨ss1', _, hsl1'⟩ := hhold_post.held_inv.wf.memSlices
      have hs1' := hsl1'.slots_ref
      rw [hss1, Result.ok.injEq] at hs1'; subst ss1'
      have hvl_r1 : atIdx.val < ss1.val.length := by
        have := hsl1'.count_le; simp only [Slice.length] at this; rw [hhold_post.count_eq, hcnt_m] at this; omega
      obtain ⟨hk_eq, hc_eq⟩ := hhold_post.slot_kept ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
      exact ⟨hvl_r1, by rw [hk_eq]; exact hv4, hc_eq⟩
    refine ⟨.Held, { s with reasm := r1 }, hrun, rfl, rfl, Or.inl ⟨rfl, ⟨{
      idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := ecn.val,
      cast := sl.cast, unit := unit1, u := u, reasmCfg := reasmCfg, timeoutEq := hto,
      heldInv := hhold_post.held_inv, idxLt := by rw [hhold_post.count_eq, hcnt_m]; exact hat,
      holdingEq := hhold_post.held_inv.holdingEq, slotV4 := hslot_v4, unitOk := hunit1_r1,
      heldOk := hheld_op, memQ := hmem, heldEq := rfl, kV4 := hk_v4, finished := hfin,
      fitLimit := hfit_lim, reasmBody := hreasm_body, reasmEcn := hecn_rfc, fullEq := hfull_eq,
      linkEq := hlg_eq.symm, whole := hrejoin.whole,
      outcome := hheld_post.handed_up.imp id fun hi => ⟨hi.protocol_icmp, hi.accepted, hi.error⟩,
      transportEq := fun pr dg heq => by
        obtain ⟨hp, hl⟩ := hheld_post.datagram pr dg heq; exact ⟨hp.trans hdat4_u1, hl⟩,
      invAfterRelease := fun r' hr' hc' hd' hh' => by
        have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
          have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
        rw [hq0]
        exact hinv.with_reasm_filter hto hr' (hc'.trans (hhold_post.count_eq.trans hcnt_m))
          (hd'.trans (hhold_post.data_max_eq.trans hdm_m)) hh' }⟩⟩⟩
  | none =>
    obtain ⟨ss', bs'0, hsl'⟩ := hwf_m.memSlices
    have hss'_eq : ss' = ss := Result.ok_injective (hsl'.slots_ref.symm.trans (by rw [hslots_m]; exact hss))
    have hbs'_eq : bs'0 = bs_m := Result.ok_injective (hsl'.memory_ref.symm.trans hbs_m)
    subst ss'; subst bs'0
    have hmatch_m := hother_match ss bs_m (by rw [hslots_m]; exact hss) hbs_m
    obtain ⟨r1, hfree_post⟩ := reasm_free_other_spec mem reasmCfg r_mut qrRest atIdx hwf_m.laws
      hwf_m.dataMaxBound hwf_m.dataMaxAligned hwf_m.holdingBound (by rw [hcnt_m]; exact hat)
      (by rw [hhold_m]; exact hhold_ne) hpw_rest
      ⟨ss, bs_m, by rw [hslots_m]; exact hss, hbs_m, hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
        fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct, hmatch_m.2.1, hmatch_m.2.2⟩
    have hc1 : r1.count = s.reasm.count := hfree_post.count_eq.trans hcnt_m
    have hd1 : r1.data_max = s.reasm.data_max := hfree_post.data_max_eq.trans hdm_m
    have hh1 : r1.holding = r1.count := by rw [hfree_post.holding_eq, hhold_m, hc1]; exact hinv.holdNone
    have hinv_drop : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
      hinv.with_reasm_filter hto hfree_post.inv hc1 hd1 hh1
    have hdone : ∀ (h' : IpHostC4 R MB) (q' : Whole.State),
        v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) →
        h'.limit.last = s.host.limit.last → h'.now = s.host.now →
        q'.reasm = qrRest → q'.sent4 = q.sent4 → q'.errors6 = q.errors6 → q'.held = none →
        IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h', reasm := r1 } q' →
        ∃ a s', V4ReassembledConfiguredPost c e4 e6 r4 r6 g4 g6 s q now atIdx k a s' :=
      fun h' q' hrun hlim hnow hrq hsq heq hhq hinv' =>
        ⟨.Done, { s with host := h', reasm := r1 }, hrun, hlim, hnow,
          Or.inr ⟨rfl, q', hrq, hsq, heq, hhq, hinv'⟩⟩
    have hprefix_none : v4.reassembled mem s now atIdx = (do
        let o1 ← v4.taken unit1
        let h ← match o1 with
          | none => ok s.host
          | some h1 =>
            if h1.protocol = v4.ICMP then do
              let cast ← v4.Host.addressed4 mem s.host h1.source h1.destination sl.cast
              let b2 ← IpEffect.castNot cast
              if b2 then ok s.host
              else do
                let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                  unit1 { start := h1.header_len, «end» := h1.total_len }
                let i4 := Slice.len message
                let i5 ← fictionet_codec.checksum.internet message
                if (i4 >= 8#usize) && (i5 = 0#u16) then do
                  let kind ← Slice.index_usize message 0#usize
                  let i6 ← Slice.index_usize message 1#usize
                  let b3 ← IpEffect.castOurs cast
                  if ((kind = 8#u8) && (i6 = 0#u8)) && b3 then do
                    let i7 ← Slice.index_usize message 4#usize
                    let i8 ← Slice.index_usize message 5#usize
                    let i9 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8]))
                    let i10 ← Slice.index_usize message 6#usize
                    let i11 ← Slice.index_usize message 7#usize
                    let i12 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11]))
                    v4.echo mem s.host h1 { identifier := i9, sequence := i12 } unit1
                  else if kind = 5#u8 then v4.handle_redirect mem s.host h1.source message
                  else ok s.host
                else ok s.host
            else ok s.host
        let r1' ← reasm.Reassembly.free mem r_mut atIdx
        ok (.Done, { s with host := h, reasm := r1' })) := by
      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
    obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
    cases ot with
    | none =>
      exact hdone s.host { q with reasm := qrRest }
        (by rw [hprefix_none, hot, bind_ok]; dsimp only; rw [bind_ok, hfree_post.ok_eq, bind_ok])
        rfl rfl rfl rfl rfl hinv.heldNone hinv_drop
    | some h1 =>
      by_cases hp1 : h1.protocol = v4.ICMP
      · obtain ⟨ac, hac, _⟩ := ok_of_spec (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
          hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
          h1.source h1.destination sl.cast)
        cases hac_n : ac with
        | Not =>
          exact hdone s.host { q with reasm := qrRest }
            (by rw [hprefix_none, hot, bind_ok]; dsimp only
                simp only [hp1, ↓reduceIte, hac, hac_n, IpEffect.castNot, bind_ok, hfree_post.ok_eq])
            rfl rfl rfl rfl rfl hinv.heldNone hinv_drop
        | Ours | Broadcast | Multicast | Acquiring =>
          have hwf1 := htaken.well_formed
          have hhl1 := htaken.header_len_eq; have htl1 := htaken.total_len_eq
          have hlen_u1 : (wire unit1.val).length = unit1.length := by simp [Slice.length]
          have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
          have htl_le1 : h1.total_len.val ≤ unit1.length := by rw [htl1, ← hlen_u1]; exact hwf1.fields.total_le_len
          obtain ⟨msg, hmsg_op, _, hmsg_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
                { start := h1.header_len, «end» := h1.total_len } ⦃ sl =>
                sl.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
                sl.length = h1.total_len.val - h1.header_len.val ⦄ by
            step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
          obtain ⟨csum, hcsum_op, _⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
          have hcn_f : IpEffect.castNot ac = ok false := by rw [hac_n]; rfl
          by_cases hgood : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true
          · have h8m : 8 ≤ msg.length := by
              have h8 := ((Bool.and_eq_true _ _).mp hgood).1
              simp only [decide_eq_true_eq] at h8; exact h8
            obtain ⟨kind, hkind, _⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
            obtain ⟨code, hcode, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
            let b3 : Bool := match ac with | .Ours => true | _ => false
            have hb3 : IpEffect.castOurs ac = ok b3 := by dsimp only [b3]; cases ac <;> rfl
            by_cases hecho_c : (((kind = 8#u8) && (code = 0#u8)) && b3) = true
            · obtain ⟨i7, hi7, _⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
              obtain ⟨i8, hi8, _⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
              obtain ⟨i10, hi10, _⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
              obtain ⟨i11, hi11, _⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
              let idU := core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])
              let sqU := core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])
              have hhl60 : h1.header_len.val ≤ 60 := by
                rw [hhl1]; unfold v4HeaderLen; have : v4Ihl (wire unit1.val) < 16 := by unfold v4Ihl; omega
                omega
              obtain ⟨h', owe, hecho⟩ := v4_echo_configured hinv_drop h1 { identifier := idU, sequence := sqU } unit1
                hhl60 (by omega) htl_le1
              have hrun_echo : v4.echo mem s.host h1 { identifier := idU, sequence := sqU } unit1 = ok h' := hecho.run
              have hl1 : lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])) = ok idU := rfl
              have hl2 : lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])) = ok sqU := rfl
              have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
                rw [hprefix_none, hot, bind_ok]; dsimp only
                simp only [hp1, ↓reduceIte, hac, hcn_f, Bool.false_eq_true, bind_ok, hmsg_op, hcsum_op, hgood, hkind, hcode, hb3,
                  hecho_c, hi7, hi8, hl1, hi10, hi11, hl2, hrun_echo, hfree_post.ok_eq]
              exact hdone h' { q with reasm := qrRest, owed := q.owed ++ owe } hrun
                (by rw [hecho.same_non_icmp]) (by rw [hecho.same_non_icmp]) rfl rfl rfl hinv.heldNone hecho.inv
            · have hecho_f : (((kind = 8#u8) && (code = 0#u8)) && b3) = false := Bool.eq_false_iff.mpr hecho_c
              by_cases hk5 : kind = 5#u8
              · obtain ⟨h', owed', hred⟩ := v4_handle_redirect_configured hinv_drop h1.source msg
                have hrun_red : v4.handle_redirect mem s.host h1.source msg = ok h' := hred.run
                have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
                  rw [hprefix_none, hot, bind_ok]; dsimp only
                  simp only [hp1, ↓reduceIte, hac, hcn_f, Bool.false_eq_true, bind_ok, hmsg_op, hcsum_op, hgood, hkind, hcode, hb3,
                    hecho_f]
                  simp only [hk5, ↓reduceIte, hrun_red, bind_ok, hfree_post.ok_eq]
                rcases hred.outcome with ⟨_, _, hinv'⟩ | ⟨qsrc, qdst, qtos, gw, _, _, _, _, _, _, hinv'_fn⟩
                · exact hdone h' { q with reasm := qrRest } hrun hred.limit_last hred.now_kept rfl rfl rfl hinv.heldNone hinv'
                · exact hdone h' { q with
                    reasm := qrRest
                    paths := { q.paths with routes := [⟨⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩, natBytes 4 gw.val⟩] }
                    owed := owed' } hrun hred.limit_last hred.now_kept rfl rfl rfl hinv.heldNone (hinv'_fn hredir_gw)
              · exact hdone s.host { q with reasm := qrRest }
                  (by rw [hprefix_none, hot, bind_ok]; dsimp only
                      simp only [hp1, ↓reduceIte, hac, hcn_f, Bool.false_eq_true, bind_ok, hmsg_op, hcsum_op, hgood, hkind, hcode, hb3,
                        hecho_f, hk5, hfree_post.ok_eq])
                  rfl rfl rfl rfl rfl hinv.heldNone hinv_drop
          · have hgood_f : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false := Bool.eq_false_iff.mpr hgood
            exact hdone s.host { q with reasm := qrRest }
              (by rw [hprefix_none, hot, bind_ok]; dsimp only
                  simp only [hp1, ↓reduceIte, hac, hcn_f, Bool.false_eq_true, bind_ok, hmsg_op, hcsum_op, hgood_f, hfree_post.ok_eq])
              rfl rfl rfl rfl rfl hinv.heldNone hinv_drop
      · exact hdone s.host { q with reasm := qrRest }
          (by rw [hprefix_none, hot, bind_ok]; dsimp only; simp only [hp1, ↓reduceIte, bind_ok, hfree_post.ok_eq])
          rfl rfl rfl rfl rfl hinv.heldNone hinv_drop

end V4ReassembledConfigured

#print axioms v4_reassembled_configured

end StackGlue.Poll
