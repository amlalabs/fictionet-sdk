import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.SpecFields.ReasmSlots
import IpLayer.Lemmas.SpecFields.ReasmFind
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.LaterClock

/-! # `Ip::end_slot` on an IPv6 reassembly

This file: `end_bind`, `end_slot6_static_spec`, `end_slot6_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem end_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- What `Ip::end_slot` on an expired IPv6 slot `atIdx` gives: the host `h1`, the
reassembly `r1` and the Time Exceeded frame owed, if any. -/
structure EndSlot6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owe : Option StackBoundary.Frame) : Prop where
  end_slot_ok : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 }
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  core : HostSameCore { s.host with now := eff } h1
  /-- At most one more ICMP message is queued. -/
  icmp_len_le : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : (∀ f, owe = some f → f.bytes.length ≤ 1280)
  /-- The slot is freed and every other slot kept. -/
  slots_freed : (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free })

/-- `Ip::end_slot` on an active slot with an IPv6 key whose reassembly `r_ent` is unfinished and past its
deadline `eff`: one `expireReasm6` step, the slot freed, `IpInv` kept. -/
theorem end_slot6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1 owe, EndSlot6Post mem c e4 e6 g4 g6 s q atIdx eff ss hvl h1 r1 owe := by
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
  rw [hsl_slot_eq] at hslot_ok
  have hinv_eff : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q :=
    ipInv_with_now hinv eff heff_ge heff_lt
  obtain ⟨ss0, bs0, hsl0⟩ := hinv.reasm.wf.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt_le := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld_m := hsl0.held_iff
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act
    rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_post⟩ :=
    reasm_free_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx hinv.reasm hat hhold_ne ss hss
  have hfree_ok := hfree_post.ok_eq
  have hrinv1 := hfree_post.inv
  have hcnt1 := hfree_post.count_eq
  have hdm1 := hfree_post.data_max_eq
  have hhold1 := hfree_post.holding_eq
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl
    rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  obtain ⟨r1', hfree_post⟩ :=
    reasm_free_wf_spec mem s.reasm atIdx hinv.reasm.wf.laws hinv.reasm.wf.dataMaxBound
      hinv.reasm.wf.dataMaxAligned hinv.reasm.wf.holdingBound hat hhold_ne
      ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
  have hfree_ok' := hfree_post.ok_eq
  have hwf1' := hfree_post.wf
  have hfree_slices := hfree_post.slices_after
  rw [hfree_ok, Result.ok.injEq] at hfree_ok'; subst hfree_ok'
  obtain ⟨ss1, bs1, hsl1⟩ := hwf1'.memSlices
  have hss1 := hsl1.slots_ref
  have hbs1 := hsl1.memory_ref
  obtain ⟨_, hss1_len, _, hss1_set, _⟩ := hfree_slices ss bs ss1 bs1 hss hbs hss1 hbs1
  have hss1_val : ss1.val = ss.val.set atIdx.val { sl with phase := .Free } := hss1_set hvl
  have hslices : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
      ss'.val = ss.val.set atIdx.val { sl with phase := .Free } := by
    intro ss' h'
    rw [hss1, Result.ok.injEq] at h'; subst h'; exact hss1_val
  let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
  have hb1_ok : (match sl.phase with
      | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
    dsimp only [b1]; cases sl.phase <;> rfl
  have hmk_inv : ∀ (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q_mid : Whole.State),
      IpInv mem c e4 e6 g4 g6 { s with host := h1 } q_mid →
      q_mid.reasm = q.reasm →
      IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
    intro h1 q_mid hm hqm
    exact
      IpInvFrame.inv_frame hm [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
          (by ip_frame_same [hfree_post.count_eq, hfree_post.data_max_eq, hfree_post.holding_eq])
          (by ip_frame_same)
          (by
            ip_frame_rest
            case reasm => exact hrinv1
            case reasmV4Ok =>
              exact fun k0 r0 hm0 hv40 =>
                  hm.reasmV4Ok k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) hv40
            case sound => exact fun k0 r0 hm0 => hm.sound k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1)
            case v4Live =>
              exact fun s0 d0 p0 i0 r0 hm0 =>
                  hm.v4Live s0 d0 p0 i0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1))
  have hk6 : ∃ sv dv iv, k = .v6 sv dv iv := by
    dsimp only [k]; unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  by_cases hsend : (b1 && (sl.head > 0#usize)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
    obtain ⟨hb1_t, hhd_pos⟩ := hsend
    have hgath : sl.phase = .Gathering := by
      cases hp : sl.phase with
      | Gathering => rfl
      | Free => simp [b1, hp] at hb1_t
      | Abandoned => simp [b1, hp] at hb1_t
      | Held => simp [b1, hp] at hb1_t
    have hhd_pos_n : 0 < sl.head.val := by scalar_tac
    obtain ⟨h1, owe, hto⟩ :=
      v6_timed_out_static_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q
        hinv_eff atIdx eff rfl hat ss bs hss hbs hvl hgath hhd_pos_n hv6 k r_ent hmem hmatch hexp_rfc hunf
        (hinv6 k r_ent hmem hk6).1
    have hinv1 := hmk_inv h1 { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
      hto.inv rfl
    refine ⟨h1, r1, owe,
      { end_slot_ok := ?_
        step := hto.step
        inv := hinv1
        count := hcnt1
        data_max := hdm1
        holding := hhold1
        core := hto.core
        icmp_len_le := hto.icmp_len_le
        owe_size := hto.owe_size
        slots_freed := hslices }⟩
    have hto_ok' : v6.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto.timed_out_ok
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine end_bind hslot_ok ?_; refine end_bind hb1_ok ?_
    have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
    have hv6' : sl.key.version = .V6 := hv6
    simp only [hcond_t, ↓reduceIte, hv6']
    exact end_bind hto_ok' (end_bind hfree_ok rfl)
  · have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
    have hab_or_z0 : r_ent.zero = none ∨ r_ent.abandoned = true := by
      cases hp : sl.phase with
      | Free => rw [hp] at hsl_act; cases hsl_act
      | Held => rw [hp] at hsl_act; cases hsl_act
      | Abandoned =>
        rcases hmatch.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
        · rw [hp] at hg; cases hg
        · exact Or.inr hab
      | Gathering =>
        have hb1_t : b1 = true := by dsimp only [b1]; rw [hp]
        have hhd0 : sl.head.val = 0 := by
          simp only [hb1_t, Bool.true_and, decide_eq_false_iff_not] at hcond_f
          scalar_tac
        exact Or.inl ((hmatch.gathering hp).head_zero_iff.mp hhd0)
    let h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
    have hinv1 := hmk_inv h1 q hinv_eff rfl
    have hq1_eq : ({ q.owe q.paths none with reasm := qr', errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => eff.val)).toList } : Whole.State) =
        { q with reasm := qr' } := by
      simp [Whole.State.owe]
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k none)
        { q.owe q.paths none with reasm := qr', errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => eff.val)).toList } := by
      refine StepExpireReasm6Facts.step (r := r_ent)
        { mem := hmem, key_v6 := hk6, timed_out := hexp_rfc, unfinished := hunf, reply := trivial,
          state_eq := ?_ }
      have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qr', Whole.State.owe, hhn]
    refine ⟨h1, r1, none,
      { end_slot_ok := ?_
        step := hstep
        inv := by rw [hq1_eq]; exact hinv1
        count := hcnt1
        data_max := hdm1
        holding := hhold1
        core := hostSameCore_refl _
        icmp_len_le := by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega
        owe_size := fun _ h => by cases h
        slots_freed := hslices }⟩
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
    refine end_bind hslot_ok ?_; refine end_bind hb1_ok ?_
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact end_bind hfree_ok rfl


theorem end_slot6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.deadline ≤ eff.val) :
    ∃ h1 r1 owe, EndSlot6Post mem c e4 e6 g4 g6 s q atIdx eff ss hvl h1 r1 owe :=
  end_slot6_static_spec mem c e4 e6 g4 g6 s q hinv (reasmV6Inv_stored hinv6)
    atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv6 r_ent hmem hmatch hunf hexp_rfc

end IpLayerV6
