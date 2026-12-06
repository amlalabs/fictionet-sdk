import IpLayer.Lemmas.V4.Reasm.Answer4OfReassembled
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.V4.Route.SourceRouteFraming

/-! # IP layer proofs: V4 Reasm (`v4.reassembled`)

This file: `step_bind`, `V4ReassembledPost`, `FreedSlot`, `v4_reassembled_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- What `v4.reassembled` does with the completed IPv4 reassembly `k` in slot `atIdx`: its run to
the arrival `a` and state `s'`, and either the datagram held or the reassembly ended. -/
structure V4ReassembledPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (atIdx : Usize) (k : FictionetSpec.Ip.Host.Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.reassembled mem s now atIdx = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome : (a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
   (a = .Done ∧ ∃ ev q', QuietStep mem c e4 e6 g4 g6 t q s' { q with held := some k } ev q')

/-- Freeing slot `atIdx` of `rx` gives `r1`, which keeps `ReasmInv` with the reassemblies `qr`
and `r0`'s count, size and held slot. -/
private structure FreedSlot
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (rx : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (atIdx : Usize)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (r0 r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : reasm.Reassembly.free mem rx atIdx = ok r1
  inv : ReasmInv mem cfg r1 qr
  count_eq : r1.count = r0.count
  data_max_eq : r1.data_max = r0.data_max
  holding_eq : r1.holding = r0.holding

/-- Unconditional specification of `v4.reassembled` on a completed IPv4 reassembly slot. -/
theorem v4_reassembled_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : Nat) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', V4ReassembledPost mem c e4 e6 g4 g6 s q now t atIdx k a s' := by
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl
  rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ :=
    reasm_unit_mut_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have humut := hmut_post.ok_eq
  have hu_val := hmut_post.val_eq
  have hu_len := hmut_post.len_eq
  have hbackU := hmut_post.write_back
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  rw [hsl1] at hu_val hu_len
  simp only [htot_sl, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  have hecn_fold := hG.ecn_eq
  have hecn_nmix := hG.ecn_no_mix
  have hzero_m := hG.zero_kept
  obtain ⟨headerLen, headerAllowed⟩ := hG.zero_source_route hv4 z hfin.right.right
  change sl.ecn.val = List.foldl (fun acc c => acc ||| 2 ^ c) 0 (r.fragments.map Fragment.ecn) at hecn_fold
  change sl.ecn.val &&& 9 ≠ 9 at hecn_nmix
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hzero_m z hfin.2.2
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header at hsh_w
  change 20 ≤ sl.head.val at h20
  change sl.head.val ≤ 60 at h60
  have hwf_s := hinv.reasm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt_le := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld_iff := hsl0.held_iff
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh := (hheld_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  -- Helper: build `ReasmInv` after `unit_mut_back u' + free` for ANY `u'` of length `unit.length`!
  have hfree_after : ∀ (u' : Slice U8), u'.length = unit.length →
      ∃ r1, FreedSlot mem (hostOf c e4 e6 g4 g6) (backU u') atIdx qrRest s.reasm r1 := by
    intro u' hu'l
    obtain ⟨hwf', hslots', hcnt', hdm', hhold', _, _, bs', hbs', hbs'l, _, hother'⟩ := hbackU u' hu'l
    obtain ⟨ss', bs'0, hsl'⟩ := hwf'.memSlices
    have hss' := hsl'.slots_ref
    have hbs'0 := hsl'.memory_ref
    have hcnt'le := hsl'.count_le
    have hblen' := hsl'.memory_fit
    have hswfs' := hsl'.slot_wf
    have hheld' := hsl'.held_iff
    have huniq' := hsl'.keys_distinct
    rw [hslots', hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs', Result.ok.injEq] at hbs'0; subst hbs'0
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
            i ≠ j →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
              (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
          (∀ (i : Nat), i < (backU u').count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < (backU u').count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
      refine ⟨ss, bs', by rw [hslots']; exact hss, hbs', hcnt'le, hblen', hswfs',
        fun i hi _ => hheld' i hi, huniq', ?_, ?_⟩
      · intro i hi hilen hne hact
        rw [hcnt'] at hi
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
          intro heq
          have hk_eq := keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq)
          exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl) hk_eq
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
      · intro k0 q0 hm0
        simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := by
          intro heq; subst heq
          have : k0 = k := hmt0.keyEq.trans hmatch.keyEq.symm
          exact hm0.2 this
        refine ⟨i, by rw [hcnt']; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
    obtain ⟨r1, hfree_post⟩ :=
      reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) (backU u') qrRest atIdx hwf'.laws
        hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
        (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    have hfree := hfree_post.ok_eq
    have hrinv1 := hfree_post.inv
    have hc1 := hfree_post.count_eq
    have hd1 := hfree_post.data_max_eq
    have hh1 := hfree_post.holding_eq
    exact ⟨r1, {
      run := hfree
      inv := hrinv1
      count_eq := hc1.trans hcnt'
      data_max_eq := hd1.trans hdm'
      holding_eq := hh1.trans hhold' }⟩
  have hinv_drop0 : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max →
      IpInv0 mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 hc1 hd1 =>
    IpInvFrame.inv0_frame hinv.toIpInv0 [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] [.reasm]
        (by ip_frame_same [hc1, hd1])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hr1
          case reasmV4Ok => exact fun k0 r0 hm0 hv40 => hinv.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40
          case sound => exact fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1
          case v4Live => exact fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
  have hinv_drop : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max → r1.holding = s.reasm.holding →
      IpInv mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
    fun r1 hr1 hc1 hd1 hh1 =>
      { hinv_drop0 r1 hr1 hc1 hd1 with
        holdNone := by show r1.holding = r1.count; rw [hh1, hc1]; exact hinv.holdNone }
  -- Unit bytes = `z.header ++ body`!
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = z.header ++ body := by
    have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
      have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨_, hle⟩
        · exact absurd hu htot_ne
        · exact hle
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
        unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simpa [Slice.length] using (show _ ≤ bs.length by omega)
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
      unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    unfold slotBase slotBytesNat at hsb this; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil] at this
    simp only [Slice.length] at hsb; omega
  have hbody_len : body.length = sl.total.val := hreasm.1
  have hmtu_b := hostOf_mtu4_ge_576 hinv.cfgOk
  by_cases hgt_mtu : Slice.len unit > s.host.config.mtu
  · obtain ⟨r1, hr1⟩ := hfree_after unit rfl
    have hfree := hr1.run
    have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v4.reassembled
      refine step_bind hslot ?_; refine step_bind humut ?_
      change (if Slice.len unit > s.host.config.mtu then _ else _) = _
      simp only [hgt_mtu, ↓reduceIte]; exact step_bind hfree rfl
    have hgt_lim : limit4 (hostOf c e4 e6 g4 g6) < z.header.length + sl.total.val := by
      have hgt_u : c.mtu.val < unit.length := by
        have h1 : s.host.config.mtu.val < unit.length := hgt_mtu
        rw [hinv.cfgEq] at h1; exact h1
      unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]
      omega
    have hstep_ov : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
      StepDropReasm4Facts.step_of (r := r) (mem := hmem) (key_v4 := hk_v4)
        (reason := ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inl hgt_lim }⟩)
        (state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
    exact ⟨.Done, { s with reasm := r1 }, {
      run := hrun,
      limit_last := rfl,
      now_kept := rfl,
      outcome := Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, {
        step := IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_ov
        below_nil := rfl
        above_nil := rfl
        up_nil := rfl
        down_nil := rfl
        time_ok := Or.inl rfl
        inv := hinv_drop r1 hr1.inv hr1.count_eq hr1.data_max_eq hr1.holding_eq
        sent4_eq := rfl
        errors6_eq := rfl }⟩ }⟩
  · have hle_mtu : unit.length ≤ c.mtu.val := by
      have : ¬ (s.host.config.mtu.val < unit.length) := by
        intro hc; exact hgt_mtu (by scalar_tac)
      rw [hinv.cfgEq] at this; omega
    -- ECN codepoint via `ecn_rfc`!
    obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
    have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
      have hba1 : byteAt z.header 1 = b1.val := by
        have h1 : byteAt (wire unit.val) 1 = b1.val := by
          rw [hb1v]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
        rw [← h1, hunit_app]; unfold byteAt
        rw [List.getElem?_append_left (by omega)]
      rw [← hba1]; exact hecn_first
    obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hecn_fold hfirst_in
      (by
        intro ⟨h0, h3⟩
        have hbit0 : (sl.ecn.val).testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
        have hbit3 : (sl.ecn.val).testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
        have h9 : sl.ecn.val &&& 9 = 9 := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_and]
          match k with
          | 0 => simp [hbit0]
          | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
          | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
          | 3 => simp [hbit3]
          | k + 4 =>
            have hlt : 9 < 2 ^ (k + 4) := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ k + 4 by omega)
              omega
            have h9k : (9 : Nat).testBit (k + 4) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
            simp [h9k]
        exact hecn_nmix h9)
    have hecn_lt4 : ecn.val < 4 := hecn_rfc.1
    obtain ⟨unit1, hrejoin⟩ :=
      ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body hunit_app hzh_len h20 h60
        (by omega) hecn_lt4
    have allowed : SourceRouteAllowed4 ipChoices (wire unit1.val) := by
      change (options4 (wire unit1.val)).any sourceRoute = false
      rw [hrejoin.options_eq, hunit_app, options4_header_append _ _ (by omega) headerLen]
      exact headerAllowed
    have hrej := hrejoin.run
    have hlen1 := hrejoin.length_eq
    have hfull_eq := hrejoin.bytes
    have hwhole1 := hrejoin.whole
    have htl1 := hrejoin.total_len
    rw [hbody_len] at hfull_eq
    have hfit_lim : z.header.length + sl.total.val ≤ limit4 (hostOf c e4 e6 g4 g6) := by
      unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]
      omega
    let r_mut := backU unit1
    obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
      hbackU unit1 hlen1
    obtain ⟨ou, hheld_op, hheld_post⟩ :=
      v4_held_spec mem c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.anyIpOff s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take sl.cast unit1 hwhole1
    have hprefix : v4.reassembled mem s now atIdx =
        (if core.option.Option.is_some ou then do
           let r1 ← reasm.Reassembly.hold mem r_mut atIdx
           ok (.Held, { s with reasm := r1 })
         else do
           let o1 ← v4.taken unit1
           let h ← match o1 with
             | none => ok s.host
             | some h1 =>
               if h1.protocol = v4.ICMP then do
                 let cast ← v4.Host.addressed4 mem s.host h1.source h1.destination sl.cast
                 let b2 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
                 if b2 then ok s.host
                 else do
                   let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                     unit1 { start := h1.header_len, «end» := h1.total_len }
                   let i4 := Slice.len message
                   let i5 ← fictionet_codec.checksum.internet message
                   if (i4 >= 8#usize) && (i5 = 0#u16) then do
                     let kind ← Slice.index_usize message 0#usize
                     let i6 ← Slice.index_usize message 1#usize
                     let b3 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false
                     if ((kind = 8#u8) && (i6 = 0#u8)) && b3 then do
                       let i7 ← Slice.index_usize message 4#usize
                       let i8 ← Slice.index_usize message 5#usize
                       let i9 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8]))
                       let i10 ← Slice.index_usize message 6#usize
                       let i11 ← Slice.index_usize message 7#usize
                       let i12 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11]))
                       v4.echo mem s.host h1 { identifier := i9, sequence := i12 } unit1
                     else if kind = 5#u8 then v4.handle_redirect mem s.host h1.source message
                     else if kind = 3#u8 then
                       if i6 = 4#u8 then do
                         let isLocal ← match cast with
                           | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false
                           | .Not => ok false | .Acquiring => ok false
                         if isLocal then v4.fragmentation_needed mem s.host h1.destination message else ok s.host
                       else ok s.host
                     else ok s.host
                   else ok s.host
               else ok s.host
           let r1 ← reasm.Reassembly.free mem r_mut atIdx
           ok (.Done, { host := h, reasm := r1 })) := by
      unfold v4.reassembled
      refine step_bind hslot ?_; refine step_bind humut ?_
      change (if Slice.len unit > s.host.config.mtu then _ else _) = _
      simp only [hgt_mtu, ↓reduceIte]
      refine step_bind hb1 ?_; refine step_bind hecn_op ?_; refine step_bind hrej ?_
      change (if true = true then _ else _) = _
      simp only [↓reduceIte]
      refine step_bind hunit_m ?_; refine step_bind hheld_op ?_; rfl
    cases ou with
    | some u =>
      have hheld_u : V4HeldDelivered _ _ _ _ _ _ _ _ := hheld_post
      have htr_u := hheld_u.datagram
      have hout_u := hheld_u.handed_up
      have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
        unfold datagram4
        have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
        rw [htl1, ← hwl, List.take_length]
      have hother_hold : ∀ ss1 bs1,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
          (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
          (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
        intro ss1 bs1 hss1 hbs1
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun h => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
        · intro i hi hilen hne hact
          rw [hcnt_m] at hi
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
          have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
            intro heq
            have hk_eq := keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq)
            exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl) hk_eq
          refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
        · intro k0 q0 hm0
          simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
          obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
          have hne : i ≠ atIdx.val := by
            intro heq; subst heq; exact hm0.2 (hmt0.keyEq.trans hmatch.keyEq.symm)
          refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
      obtain ⟨r1, hhold_post⟩ :=
        reasm_hold_other_spec mem (hostOf c e4 e6 g4 g6) r_mut qrRest atIdx k hwf_m
          (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_hold
      have hhold_op := hhold_post.ok_eq
      have hheldInv1 := hhold_post.held_inv
      have hcnt1 := hhold_post.count_eq
      have hdm1 := hhold_post.data_max_eq
      have hheld_eq := hhold_post.held_eq
      have hkc1 := hhold_post.slot_kept
      have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_op, bind_ok]
      have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
        have := hheld_eq.trans hunit_m
        have hhi_eq : r1.holding = atIdx := hheldInv1.holdingEq
        have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
        unfold reasm.Reassembly.held at this
        simp only [hhi_eq, hge1, ↓reduceIte] at this
        exact this
      have hslot_v4 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
          ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V4 ∧
            (ss1.val[atIdx.val]'h).cast = sl.cast := by
        intro ss1 hss1
        obtain ⟨ss1', _, hsl1'⟩ := hheldInv1.wf.memSlices
        have hss1' := hsl1'.slots_ref
        have hcnt1_le := hsl1'.count_le
        rw [hss1, Result.ok.injEq] at hss1'; subst hss1'
        have hvl_r1 : atIdx.val < ss1.val.length := by
          simp only [Slice.length] at hcnt1_le; rw [hcnt1, hcnt_m] at hcnt1_le; omega
        obtain ⟨hk_eq, hc_eq⟩ := hkc1 ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
        exact ⟨hvl_r1, by rw [hk_eq]; exact hv4, hc_eq⟩
      refine ⟨.Held, { s with reasm := r1 }, {
        run := hrun,
        limit_last := rfl,
        now_kept := rfl,
        outcome := Or.inl ⟨rfl, ⟨?_⟩⟩ }⟩
      exact
        { idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := ecn.val,
          cast := sl.cast, unit := unit1, u := u,
          heldInv := hheldInv1,
          idxLt := by rw [hcnt1, hcnt_m]; exact hat,
          holdingEq := hheldInv1.holdingEq,
          slotV4 := hslot_v4,
          unitOk := hunit1_r1,
          heldOk := hheld_op,
          memQ := hmem, heldEq := rfl, kV4 := hk_v4, finished := hfin, fitLimit := hfit_lim,
          reasmBody := hreasm, reasmEcn := hecn_rfc, fullEq := hfull_eq, linkEq := hlg_eq.symm,
          whole := hwhole1,
          outcome := hout_u.imp id fun hi => ⟨hi.protocol_icmp, hi.accepted, hi.error⟩,
          transportEq := fun pr dg heq => by
            obtain ⟨hp, hl⟩ := htr_u pr dg heq
            exact ⟨hp.trans hdat4_u1, hl⟩,
          hostInv := by
            have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
            rw [hq0]; exact hinv_drop0 r1 hheldInv1.toReasmInv (hcnt1.trans hcnt_m) (hdm1.trans hdm_m) }
    | none =>
      obtain ⟨r1, hr1⟩ := hfree_after unit1 hlen1
      have hfree := hr1.run
      -- Exact RFC helpers for `v4.held = none`: `.completeReasm4 ... .none` (unaccepted),
      -- `.completeReasmIcmp4 ... .none act []` (accepted ICMPv4), and `.dropReasm4` (ICMP queue non-empty).
      have hcomp4_none :
          ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r1 })) →
          ∃ a s', V4ReassembledPost mem c e4 e6 g4 g6 s q now t atIdx k a s' := by
        intro hnacc hrun
        have hstep_c4 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
          StepCompleteReasm4Facts.step {
            r := r
            n := sl.total.val
            z := z
            body := body
            code := ecn.val
            mem := hmem
            key_v4 := hk_v4
            finished := hfin
            fits := hfit_lim
            reassembles := hreasm
            ecn := hecn_rfc
            full_eq := hfull_eq
            link_group := hlg_eq.symm
            recv := fun h => hnacc h.1
            not_accepted_icmp := fun h => hnacc h.2
            state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
        exact ⟨.Done, { host := s.host, reasm := r1 }, {
          run := hrun,
          limit_last := rfl,
          now_kept := rfl,
          outcome := Or.inr ⟨rfl, .completeReasm4 k (wire unit1.val) (castOf sl.cast) .none, { q with reasm := qrRest }, {
            step := IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_c4
            below_nil := rfl
            above_nil := rfl
            up_nil := rfl
            down_nil := rfl
            time_ok := Or.inl rfl
            inv := hinv_drop r1 hr1.inv hr1.count_eq hr1.data_max_eq hr1.holding_eq
            sent4_eq := rfl
            errors6_eq := rfl }⟩ }⟩
      let nextCache := q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast)
      let qNext := { q with reasm := qrRest, pmtu4 := nextCache }
      have hcomp4_icmp : ∀ (act : Icmp4Action) (slots : P4) (flag : Bool),
          v4Protocol (wire unit1.val) = 1 →
          Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
          RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none →
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] q.paths →
          Pmtu4Related mem { s.host with pmtu4 := slots, has_pmtu4 := flag } nextCache →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := { s.host with pmtu4 := slots, has_pmtu4 := flag }, reasm := r1 })) →
          ∃ a s', V4ReassembledPost mem c e4 e6 g4 g6 s q now t atIdx k a s' := by
        intro act slots flag hp1v hacc1 hri_none hans cache hrun
        have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) qNext :=
StepCompleteReasmIcmp4Facts.step {
            r := r
            n := sl.total.val
            z := z
            body := body
            code := ecn.val
            mem := hmem
            key_v4 := hk_v4
            finished := hfin
            fits := hfit_lim
            reassembles := hreasm
            ecn := hecn_rfc
            full_eq := hfull_eq
            link_group := hlg_eq.symm
            icmp_protocol := hp1v
            accepted := hacc1
            recv_icmp := hri_none
            paths := q.paths
            owed' := q.owed
            answer := hans
            rerouted := rerouted_refl _ _ _
            state_eq := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qNext, nextCache, qrRest, hhn] }
        have inv : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu4 := slots, has_pmtu4 := flag }, reasm := r1 } qNext :=
          let base := hinv_drop r1 hr1.inv hr1.count_eq hr1.data_max_eq hr1.holding_eq
          IpInvFrame.inv_frame base [.pmtu4, .hasPmtu4] [.pmtu4]
              (by ip_frame_same)
              (by ip_frame_same)
              (by
                ip_frame_rest
                case pmtu4 => exact cache)
        exact ⟨.Done, { host := { s.host with pmtu4 := slots, has_pmtu4 := flag }, reasm := r1 }, {
          run := hrun,
          limit_last := rfl,
          now_kept := rfl,
          outcome := Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [], qNext, {
            step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
            below_nil := rfl
            above_nil := rfl
            up_nil := rfl
            down_nil := rfl
            time_ok := Or.inr rfl
            inv := inv
            sent4_eq := rfl
            errors6_eq := rfl }⟩ }⟩
      have hdrop_icmp_busy : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
          v4Protocol (wire unit1.val) = 1 →
          s.host.icmp.len.val = s.host.icmp.count.val →
          h'.limit.last = s.host.limit.last → h'.now = s.host.now →
          IpInv mem c e4 e6 g4 g6 { host := h', reasm := r1 } { q with reasm := qrRest } →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 })) →
          ∃ a s', V4ReassembledPost mem c e4 e6 g4 g6 s q now t atIdx k a s' := by
        intro h' hp1v hpos hlim' hnow' hinv' hrun
        have hq_ne : q.ring ≤ q.owed.length := by
          have hl := hinv.owed.frames_len
          have hr := hinv.ringFrozen
          omega
        have hqueue : Reasm4IcmpQueueFull (hostOf c e4 e6 g4 g6) q r sl.total.val z :=
          { body := body, code := ecn.val, queue_full := hq_ne, fits := hfit_lim,
            reassembles := hreasm, ecn := hecn_rfc, icmp_protocol := by rw [← hfull_eq]; exact hp1v }
        have hstep_b : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
          StepDropReasm4Facts.step_of (r := r) (mem := hmem) (key_v4 := hk_v4)
            (reason := ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inr ⟨hqueue⟩ }⟩)
            (state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
        exact ⟨.Done, { host := h', reasm := r1 }, {
          run := hrun,
          limit_last := hlim',
          now_kept := hnow',
          outcome := Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, {
            step := IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_b
            below_nil := rfl
            above_nil := rfl
            up_nil := rfl
            down_nil := rfl
            time_ok := Or.inl rfl
            inv := hinv'
            sent4_eq := rfl
            errors6_eq := rfl }⟩ }⟩
      obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
      cases ot with
      | none =>
        exact hcomp4_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
          (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
      | some h1 =>
        have htk1 : TakenPost _ _ := htaken
        have hwf1 := htk1.well_formed
        have hclean1 := htk1.clean
        have hmean1_ex := htk1.meaning
        have hhl1 := htk1.header_len_eq
        have htl1 := htk1.total_len_eq
        have hpr1 := htk1.protocol_eq
        have hsrc1 := htk1.source_eq
        have hdst1 := htk1.destination_eq
        have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
        by_cases hp1 : h1.protocol = 1#u8
        · have hp1v : v4Protocol (wire unit1.val) = 1 := by rw [← hpr1, hp1]; rfl
          obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
            (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
              hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
              h1.source h1.destination sl.cast)
          have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire unit1.val) hwf1.1
            h1.source h1.destination hsrc1 hdst1 sl.cast
          rw [← hac_eq] at haddr_iff
          obtain ⟨hne_not, hours, hbc1, hmc1⟩ := haddr_iff
          by_cases hac_not : ac = .Not
          · exact hcomp4_none (fun hacc => hne_not.mpr hacc.2.2.1 hac_not) (by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hot, bind_ok, hicmp_n, hp1, hac, hac_not, r_mut, hfree])
          · have hac_acq : ac ≠ .Acquiring := by
              rw [hac_eq]; split_ifs <;> cases sl.cast <;> nofun
            have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := hne_not.mp hac_not
            have hacc1 : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) :=
              ⟨hwf1, hwhole1, haddr1, hclean1⟩
            have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
            have htl_le1 : h1.total_len.val ≤ unit1.length := by
              have := hwf1.fields.total_le_len; rw [wire_length] at this; rw [htl1]; exact this
            obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
                  { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
                  sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
                  sl0.length = h1.total_len.val - h1.header_len.val ⦄ by
              step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
            have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
              rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen
              simp only [List.slice, wire_take, wire_drop]
            have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by
              rw [← hmsg_w, wire_length]
            obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
            have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by
              rw [← hmsg_w]; exact hcsum_iff
            have hmatch_not_all : ∀ x : v4.Cast4, x ≠ .Not →
                (match x with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false) = ok false :=
              fun x hx => by cases x <;> first | exact absurd rfl hx | rfl
            have hmatch_not := hmatch_not_all ac hac_not
            by_cases hok_mc : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false
            · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := by
                intro hia
                obtain ⟨hcv, h8, _⟩ := hia.2.2 none
                unfold control4 at hcv h8; rw [hmsg_wlen] at h8
                have hge8 : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
                have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
                simp [hge8, hcs0] at hok_mc
              have cacheUnchanged : q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6)
                  (wire unit1.val) (castOf sl.cast) = q.pmtu4 := by
                unfold Pmtu4Cache.observeIcmp
                dsimp only
                split
                · rename_i learn
                  have valid : ChecksumVerifies (payload4 (wire unit1.val)) := learn.2.2.1
                  have quote := (Pmtu4Learns.of_cond learn).quoted_protocol
                  have long : 20 ≤ ((payload4 (wire unit1.val)).drop 8).length := by
                    by_contra short
                    simp [quotedProtocol4] at quote
                    exact short (by simpa only [List.length_drop] using quote.1)
                  rw [List.length_drop, hmsg_wlen] at long
                  have enough : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
                  have checksum : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr valid)
                  simp [enough, checksum] at hok_mc
                · rfl
              exact hcomp4_icmp .discard s.host.pmtu4 s.host.has_pmtu4 hp1v hacc1 (fun h => hnia h.1)
                ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩
                (by change Pmtu4Related mem s.host nextCache; unfold nextCache; rw [cacheUnchanged]; exact hinv.pmtu4) (by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc, r_mut, hfree])
            · have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true :=
                Bool.eq_true_of_not_eq_false hok_mc
              have hok_p := hok_mc_t
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_p
              have h8m : 8 ≤ msg.length := by scalar_tac
              have h8 : 8 ≤ (payload4 (wire unit1.val)).length := by omega
              have hcv : ChecksumVerifies (payload4 (wire unit1.val)) := hcsum_cv.mp (by rw [hok_p.2]; rfl)
              obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
              obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
              have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
                rw [← hmsg_w, hkind_eq]; unfold byteAt wire
                simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
              have hbt1 : byteAt (payload4 (wire unit1.val)) 1 = code.val := by
                rw [← hmsg_w, hcode_eq]; unfold byteAt wire
                simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
              obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
              by_cases hcond8 : ((kind = 8#u8) ∧ (code = 0#u8)) ∧ ac = .Ours
              · obtain ⟨⟨hk8, hc0_u⟩, hac_ours⟩ := hcond8
                have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
                have hc0 : byteAt (payload4 (wire unit1.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
                obtain ⟨_, hloc_d, _⟩ := hours.mp hac_ours
                obtain ⟨i7, hi7, hi7v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
                obtain ⟨i8, hi8, hi8v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
                obtain ⟨i10, hi10, hi10v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
                obtain ⟨i11, hi11, hi11v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
                let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])
                let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])
                have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 4) := by
                  apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                  have hval : idU.val = i7.val * 256 + i8.val := by
                    dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                  have hbe : be16 (payload4 (wire unit1.val)) 4 = i7.val * 256 + i8.val := by
                    rw [← hmsg_w]; unfold be16 beNat byteAt wire
                    simp [List.range_succ, hi7v, hi8v,
                      List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                      List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
                  rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i7; have := u8_lt i8; omega)]
                have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 6) := by
                  apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                  have hval : sqU.val = i10.val * 256 + i11.val := by
                    dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                  have hbe : be16 (payload4 (wire unit1.val)) 6 = i10.val * 256 + i11.val := by
                    rw [← hmsg_w]; unfold be16 beNat byteAt wire
                    simp [List.range_succ, hi10v, hi11v,
                      List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                      List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
                  rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i10; have := u8_lt i11; omega)]
                have hmean_echo : icmp4Meaning (payload4 (wire unit1.val)) =
                    some (.echo 0 idU.bv sqU.bv ((payload4 (wire unit1.val)).drop 8)) := by
                  unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                  rw [ht8, hc0, ← hid_eq, ← hsq_eq]
                  simp [show ¬ (payload4 (wire unit1.val)).length < 8 by omega]
                obtain ⟨h', hecho_post⟩ :=
                  v4_echo_spec mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest }
                    (hinv_drop r1 hr1.inv hr1.count_eq hr1.data_max_eq hr1.holding_eq) h1 { identifier := idU, sequence := sqU } unit1
                    (wire unit1.val) rfl hwf1 hwhole1 hclean1 allowed hp1v (castOf sl.cast) haddr1 hloc_d
                    hhl1 htl1 hsrc1 hdst1 d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
                have hecho := hecho_post.run
                have hlim' := hecho_post.limit_last
                have hnow' := hecho_post.now_kept
                have hres := hecho_post.outcome
                have hrun_echo : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hcode_op, hac_ours, hk8, hc0_u, decide_true, Bool.and_self,
                    hi7, hi8, hi10, hi11, lift, idU, sqU, hecho, r_mut, hfree]
                rcases hres with ⟨hpos, hinv'⟩ | ⟨act, owe, hans, hinv'⟩
                · exact hdrop_icmp_busy h' hp1v hpos hlim' hnow' hinv' hrun_echo
                · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                    refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                    have heq4 := hquoted.error_quote
                    rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                  have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                      (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe)
                      { q with owed := q.owed ++ owe, reasm := qrRest } :=
StepCompleteReasmIcmp4Facts.step {
                      r := r
                      n := sl.total.val
                      z := z
                      body := body
                      code := ecn.val
                      mem := hmem
                      key_v4 := hk_v4
                      finished := hfin
                      fits := hfit_lim
                      reassembles := hreasm
                      ecn := hecn_rfc
                      full_eq := hfull_eq
                      link_group := hlg_eq.symm
                      icmp_protocol := hp1v
                      accepted := hacc1
                      recv_icmp := hri_none
                      paths := q.paths
                      owed' := q.owed
                      answer := hans
                      rerouted := rerouted_refl _ _ _
                      state_eq := by
                          have notUnreachable : icmpType (payload4 (wire unit1.val)) ≠ 3 := by
                            unfold icmpType; rw [ht8]; decide
                          simp only [Pmtu4Cache.observeIcmp, notUnreachable, false_and, and_false, ↓reduceIte]
                          have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
                  exact ⟨.Done, { host := h', reasm := r1 }, {
                    run := hrun_echo,
                    limit_last := hlim',
                    now_kept := hnow',
                    outcome := Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe, { q with owed := q.owed ++ owe, reasm := qrRest }, {
                      step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
                      below_nil := rfl
                      above_nil := rfl
                      up_nil := rfl
                      down_nil := rfl
                      time_ok := Or.inr rfl
                      inv := hinv'
                      sent4_eq := rfl
                      errors6_eq := rfl }⟩ }⟩
              · have hb3_all : ∀ x : v4.Cast4,
                    (match x with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false) =
                    ok (decide (x = .Ours)) := fun x => by cases x <;> simp
                have hb3_eval := hb3_all ac
                have hcond8_f : (((kind = 8#u8) && (code = 0#u8)) && decide (ac = .Ours)) = false := by
                  by_cases h1 : kind = 8#u8
                  · by_cases h2 : code = 0#u8
                    · by_cases h3 : ac = .Ours
                      · exact absurd ⟨⟨h1, h2⟩, h3⟩ hcond8
                      · simp [h1, h2, h3]
                    · simp [h1, h2]
                  · simp [h1]
                by_cases hk5 : kind = 5#u8
                · have ht5 : byteAt (payload4 (wire unit1.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
                  obtain ⟨h', hred⟩ :=
                    handle_redirect_spec mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest }
                      (hinv_drop r1 hr1.inv hr1.count_eq hr1.data_max_eq hr1.holding_eq) (wire unit1.val) hwf1 hwhole1 hclean1 hp1v (castOf sl.cast) haddr1
                      d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
                  have hred_run := hred.run
                  have hred_res := hred.reply
                  have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                    rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                      hkind_op, hcode_op, hb3_eval, hcond8_f]
                    simp only [hk5, ↓reduceIte, hred_run, bind_ok, r_mut, hfree]
                  obtain ⟨act, st', owed', hreply⟩ := hred_res
                  have hans := hreply.answer
                  have hrer := hreply.rerouted
                  have hinv' := hreply.inv
                  have hlim' := hreply.limit_last
                  have hnow' := hreply.now_kept
                  · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                      refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                      have heq4 := hquoted.error_quote
                      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                    have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                        (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [])
                        { q with paths := st', owed := owed', reasm := qrRest } :=
StepCompleteReasmIcmp4Facts.step {
                        r := r
                        n := sl.total.val
                        z := z
                        body := body
                        code := ecn.val
                        mem := hmem
                        key_v4 := hk_v4
                        finished := hfin
                        fits := hfit_lim
                        reassembles := hreasm
                        ecn := hecn_rfc
                        full_eq := hfull_eq
                        link_group := hlg_eq.symm
                        icmp_protocol := hp1v
                        accepted := hacc1
                        recv_icmp := hri_none
                        paths := st'
                        owed' := owed'
                        answer := hans
                        rerouted := hrer
                        state_eq := by
                          have notUnreachable : icmpType (payload4 (wire unit1.val)) ≠ 3 := by
                            unfold icmpType; rw [ht5]; decide
                          simp only [Pmtu4Cache.observeIcmp, notUnreachable, false_and, and_false, ↓reduceIte]
                          have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
                    exact ⟨.Done, { host := h', reasm := r1 }, {
                      run := hrun_red,
                      limit_last := hlim',
                      now_kept := hnow',
                      outcome := Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [], { q with paths := st', owed := owed', reasm := qrRest }, {
                        step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
                        below_nil := rfl
                        above_nil := rfl
                        up_nil := rfl
                        down_nil := rfl
                        time_ok := Or.inr rfl
                        inv := hinv'
                        sent4_eq := rfl
                        errors6_eq := rfl }⟩ }⟩
                · let packet := wire unit1.val
                  let cfg := hostOf c e4 e6 g4 g6
                  have destination := destination_bytes packet h1.destination hwf1.1 hdst1
                  have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h1.destination := by
                    rw [destination]
                    exact local4_hostOf_iff c e4 e6 g4 g6 h1.destination
                  have linkEq : castOf sl.cast ≠ .broadcast ↔ sl.cast ≠ .Broadcast := by
                    cases sl.cast <;> simp [castOf]
                  have typeEq : icmpType (payload4 packet) = 3 ↔ kind = 3#u8 := by
                    change byteAt (payload4 (wire unit1.val)) 0 = 3 ↔ _
                    rw [hbt0]
                    exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
                  have codeEq : icmpCode (payload4 packet) = 4 ↔ code = 4#u8 := by
                    change byteAt (payload4 (wire unit1.val)) 1 = 4 ↔ _
                    rw [hbt1]
                    exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
                  have mtuFloor : 68 ≤ cfg.mtu4 := by
                    change 68 ≤ c.mtu.val
                    have bound := hinv.cfgOk.mtu_ge
                    split at bound <;> omega
                  obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor⟩ := hinv.pmtu4
                  obtain ⟨slots, flag, after, run, view, cache, floor⟩ :
                    ∃ (slots : P4) (flag : Bool) (after : Slice PathMtu4),
                      (if kind = 3#u8 then
                        if code = 4#u8 then do
                          let isLocal ← match ac with
                            | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false
                            | .Not => ok false | .Acquiring => ok false
                          if isLocal then v4.fragmentation_needed mem s.host h1.destination msg else ok s.host
                        else ok s.host
                      else ok s.host) = ok { s.host with pmtu4 := slots, has_pmtu4 := flag } ∧
                      IpLayerPmtu.Pmtu4View mem { s.host with pmtu4 := slots, has_pmtu4 := flag } after ∧
                      IpLayerPmtu.ipv4CacheOf after s.host.path_mtu_entries.1.val = nextCache ∧
                      ∀ row ∈ after.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val := by
                    by_cases enable : kind = 3#u8 ∧ code = 4#u8 ∧ ac = .Ours
                    · obtain ⟨slots, flag, after, native, view, cache, floor⟩ :=
                        fragmentation_needed_observed mem hinv.memLaws s.host h1.destination msg h8m cfg.mtu4 mtuFloor
                          hinv.cfgOk.mtu_le hinv.pmax.payload4 entries pmtuView pmtuFloor
                      refine ⟨slots, flag, after, by simp only [enable.1, enable.2.1, enable.2.2, ↓reduceIte, bind_ok, native], view, ?_, floor⟩
                      have isLocal := localEq.mpr (hours.mp enable.2.2).2.1
                      have unicast := linkEq.mpr (hours.mp enable.2.2).2.2
                      have checksum : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := hcv
                      rw [cache, hmsg_w, ← pmtuRead, ← destination]
                      simp [nextCache, packet, cfg, Pmtu4Cache.observeIcmp, isLocal, unicast, checksum,
                        typeEq.mpr enable.1, codeEq.mpr enable.2.1]
                    · refine ⟨s.host.pmtu4, s.host.has_pmtu4, entries, ?_, pmtuView, ?_, pmtuFloor⟩
                      · by_cases k : kind = 3#u8
                        · by_cases c : code = 4#u8
                          · have notOurs : ac ≠ .Ours := fun eq => enable ⟨k, c, eq⟩
                            simp [k, c, hb3_eval, notOurs]
                          · simp [k, c]
                        · simp [k]
                      · unfold nextCache Pmtu4Cache.observeIcmp
                        dsimp only
                        split
                        · rename_i valid
                          exact False.elim (enable ⟨typeEq.mp (Pmtu4Learns.of_cond valid).icmp_type,
                            codeEq.mp (Pmtu4Learns.of_cond valid).icmp_code,
                            hours.mpr ⟨haddr1, localEq.mp (Pmtu4Learns.of_cond valid).local_recipient, linkEq.mp (Pmtu4Learns.of_cond valid).not_broadcast⟩⟩)
                        · exact pmtuRead.symm
                  have hrun_oth : v4.reassembled mem s now atIdx =
                      ok (.Done, { host := { s.host with pmtu4 := slots, has_pmtu4 := flag }, reasm := r1 }) := by
                    rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                      hkind_op, hcode_op, hb3_eval, hcond8_f, hk5]
                    simp only [hb3_eval, bind_ok] at run
                    rw [run]
                    simp only [bind_ok, r_mut, hfree]
                  have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none :=
                    (hheld_post.resolve_left (fun hn => hn hacc1)).2
                  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
                    specDest_choice c e4 e6 g4 g6 (wire unit1.val) hwf1.1 (castOf sl.cast) haddr1 d_m hdm
                  obtain ⟨act, hans⟩ := answer4_of_reassembled_icmp mem c e4 e6 g4 g6 s q hinv t sl unit1 h1 hdst1 ac
                    hbc1 hmc1 hac_not hac_acq h8 kind code hbt0 hbt1 d_m hdm hdm_pay hcond8 hk5 spec_c hspec_c hown_c hdst_c
                  exact hcomp4_icmp act slots flag hp1v hacc1 hri_none hans ⟨after, view, cache.symm, floor⟩ hrun_oth
        · have hp1_ne : v4Protocol (wire unit1.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr1, e]; rfl))
          exact hcomp4_none (hheld_post.resolve_right (fun h => hp1_ne h.1)) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, r_mut, hfree])

end IpLayerV4
