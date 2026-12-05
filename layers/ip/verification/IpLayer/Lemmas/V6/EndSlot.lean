import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.SpecFields.ReasmSlots
import IpLayer.Lemmas.SpecFields.ReasmFind
import IpLayer.Lemmas.SpecFields.StepReasm6

/-! # `Ip::end_slot` on an IPv6 reassembly

This file: `end_bind`, `ArrivalPre6`, `end_slot6_static_spec`, `end_slot6_spec`, `expire_key6_static_spec`, `expire_key6_carried_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

private theorem end_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- The silent `expireReasm6` event `ev0` an IPv6 arrival logs ahead of its own event, when the
reassembly of the arriving fragment's key has passed its deadline (`Ip::expire_key`). -/
structure ArrivalExpired6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (eff : U64)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q q0 : Whole.State) (pre : List Whole.Ev)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop) (ev0 : Whole.Ev) : Prop where
  pre_eq : pre = [ev0]
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev0 q0
  below : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev0 = []
  above : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev0 = []
  up : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev0 = []
  down : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev0 = []
  time : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev0 = some eff.val
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  entries : ReasmV6Entries zeroOk q0.reasm
  now_eq : s1.host.now = eff
  sent4_eq : q0.sent4 = q.sent4
  core : HostSameCore { s.host with now := eff } s1.host

/-- What an IPv6 arrival logs ahead of its own event: nothing, or the silent `expireReasm6` that ended the
reassembly of the arriving fragment's key because its deadline had come (`Ip::expire_key`). -/
def ArrivalPre6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (eff : U64)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q q0 : Whole.State) (pre : List Whole.Ev)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop := V6ZeroOk (hostOf c e4 e6 g4 g6)) : Prop :=
  (pre = [] ∧ s1 = s ∧ q0 = q) ∨
  (∃ ev0, ArrivalExpired6 mem c e4 e6 g4 g6 eff s s1 q q0 pre zeroOk ev0)

/-- What `Ip::end_slot` on an expired IPv6 slot `atIdx` gives: the host `h1`, the
reassembly `r1` and the Time Exceeded frame owed, if any. -/
structure EndSlot6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (owe : Option StackBoundary.Frame) : Prop where
  end_slot_ok : Ip.end_slot mem s atIdx eff = ok { host := h1, reasm := r1 }
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)),
          errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
  inv : IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 }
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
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
    (hexp_rfc : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val) :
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
  have hmk_inv : ∀ (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q_mid : Whole.State),
      IpInv mem c e4 e6 g4 g6 { s with host := h1 } q_mid →
      q_mid.reasm = q.reasm →
      IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
    intro h1 q_mid hm hqm
    exact
      { memLaws := hm.memLaws, cfgEq := hm.cfgEq, cfgOk := hm.cfgOk, pmax := hm.pmax.frame rfl rfl rfl,
        addr4 := hm.addr4, addr6 := hm.addr6, groups4 := hm.groups4, groups6 := hm.groups6,
        last4 := hm.last4, last4Redir := hm.last4Redir, last6 := hm.last6,
        reasm := hrinv1,
        reasmV4Ok := fun k0 r0 hm0 hv40 =>
          hm.reasmV4Ok k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) hv40,
        owed := hm.owed, icmpCountHalf := hm.icmpCountHalf, icmpSize := hm.icmpSize,
        owedOk := hm.owedOk, limit := hm.limit, limit4 := hm.limit4, limitNow := hm.limitNow,
        paths := hm.paths, sent4Atomic := hm.sent4Atomic, heldNone := hm.heldNone,
        holdNone := by show r1.holding = r1.count; rw [hhold1, hcnt1]; exact hm.holdNone,
        defaults := hm.defaults, pmtu := hm.pmtu, pmtu4 := hm.pmtu4, acquiring4 := hm.acquiring4,
        frozen := hm.frozen_of rfl rfl hcnt1 rfl hdm1,
        sound := fun k0 r0 hm0 => hm.sound k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1),
        v4Live := fun s0 d0 p0 i0 r0 hm0 =>
          hm.v4Live s0 d0 p0 i0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) }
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
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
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
    let h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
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
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
    refine end_bind hslot_ok ?_; refine end_bind hb1_ok ?_
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact end_bind hfree_ok rfl

#print axioms end_slot6_static_spec

theorem end_slot6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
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
    (hexp_rfc : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val) :
    ∃ h1 r1 owe, EndSlot6Post mem c e4 e6 g4 g6 s q atIdx eff ss hvl h1 r1 owe :=
  end_slot6_static_spec mem c e4 e6 g4 g6 s q hinv (reasmV6Inv_stored hinv6)
    atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv6 r_ent hmem hmatch hunf hexp_rfc

/-- What `Ip::expire_key` on an IPv6 key gives, with the reassemblies' zero headers stored. -/
structure ExpireKey6StaticPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  expire_key_ok : Ip.expire_key mem s key eff = ok s1
  arrival_pre : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  reasm6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  config : s1.host.config = s.host.config
  now_le : s1.host.now.val ≤ eff.val
  sent4 : q0.sent4 = q.sent4
  /-- Nothing logged means nothing changed. -/
  pre_nil : (pre = [] → s1 = s ∧ q0 = q)
  reasm_subset : (∀ e ∈ q0.reasm, e ∈ q.reasm)
  /-- Every reassembly of `key` left is before its deadline at `eff`. -/
  key_unexpired : (∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key))

/-- What `Ip::expire_key` on an IPv6 key gives, with the carried reassembly invariant. -/
structure ExpireKey6CarriedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (live : Prop) (key : reasm.Key) (eff : U64)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  expire_key_ok : Ip.expire_key mem s key eff = ok s1
  arrival_pre : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  reasm6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  config : s1.host.config = s.host.config
  now_le : s1.host.now.val ≤ eff.val
  sent4 : q0.sent4 = q.sent4
  /-- Nothing logged means nothing changed. -/
  pre_nil : (pre = [] → s1 = s ∧ q0 = q)
  reasm_subset : (∀ e ∈ q0.reasm, e ∈ q.reasm)
  /-- Every reassembly of `key` left is before its deadline at `eff`. -/
  key_unexpired : (∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key))

/-- `Ip::expire_key` for a key of an IPv6 datagram: the slot of `key`, when its deadline has come, is ended by
one `expireReasm6`; afterwards no reassembly of `key` is past its deadline at `eff`. -/
theorem expire_key6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv6 : key.version = .V6)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey6StaticPost mem c e4 e6 g4 g6 s q key eff s1 q0 pre := by
  obtain ⟨ss, bs, idx, hfind_post⟩ :=
    reasm_find_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key hinv.reasm hcanon
  have hss := hfind_post.slots_ref
  have hbs := hfind_post.memory_ref
  have hfind := hfind_post.ok_eq
  have hle := hfind_post.le_count
  have hmiss := hfind_post.missing
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨r_ent, hfound_at⟩ := hfind_post.found_at hlt
    have hvl := hfound_at.idx_lt; have hact := hfound_at.active; have hkey := hfound_at.key_eq
    have hmemq := hfound_at.mem; have hmatch := hfound_at.slot_matches
    obtain ⟨ss', bs', b, hexp_at⟩ :=
      reasm_expired_at mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm idx eff hinv.reasm hlt
    have hvl' := hexp_at.idx_lt; have hexp_post := hexp_at.post
    have hss' := hexp_post.slots_ref
    have hbs' := hexp_post.memory_ref
    have hexp_ok := hexp_post.ok_eq
    have hb_iff := hexp_post.expired_iff
    rw [hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) := by
        intro h; have := hb_iff.mpr h; cases this
      refine ⟨s, q, [],
        { expire_key_ok := ?_
          arrival_pre := Or.inl ⟨rfl, rfl, rfl⟩
          inv := hinv
          reasm6 := hinv6
          count := rfl
          data_max := rfl
          holding := rfl
          config := rfl
          now_le := heff_ge
          sent4 := rfl
          pre_nil := fun _ => ⟨rfl, rfl⟩
          reasm_subset := fun _ he => he
          key_unexpired := ?_ }⟩
      · unfold Ip.expire_key
        refine end_bind hfind ?_
        simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
        refine end_bind hexp_ok ?_
        simp
      · intro r hr
        have hpw := hinv.reasm.pairwise
        have hq_eq : r = r_ent := pairwise_unique_val hpw hr hmemq
        subst hq_eq
        have h1 := hmatch.firstEq
        have h2 := hmatch.timeoutEq
        have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
          fun h => hnot ⟨hact, h⟩
        omega
    | true =>
      obtain ⟨hsl_act, _⟩ := hb_iff.mp rfl
      obtain ⟨r_e2, hentry⟩ := hexp_post.on_expired rfl
      have hmem2 := hentry.mem; have hmatch2 := hentry.slot_matches; have hexp2 := hentry.past_timeout
      have hkey_eq : (ss.val[idx.val]'hvl').key = key := hkey
      have hmem3 : (keyOf (ss.val[idx.val]'hvl').key, r_ent) ∈ q.reasm := by rw [hkey_eq]; exact hmemq
      have hq_eq : r_e2 = r_ent := pairwise_unique_val hinv.reasm.pairwise hmem2 hmem3
      subst hq_eq
      have hv6' : (ss.val[idx.val]'hvl').key.version = .V6 := by rw [hkey_eq]; exact hv6
      obtain ⟨h1, r1, owe, hes⟩ :=
        end_slot6_static_spec mem c e4 e6 g4 g6 s q hinv hinv6 idx eff heff_ge heff_lt hlt ss bs hss hbs hvl' hsl_act hv6'
          r_e2 hmem2 hmatch2 (hunf _ hmem2) hexp2
      have hstep := hes.step
      have hinv1 := hes.inv
      rw [hkey_eq] at hstep hinv1
      have hnow1 : h1.now = eff := hes.core.now_eq
      have hcfg1 : h1.config = s.host.config := hes.core.config
      refine ⟨{ host := h1, reasm := r1 }, _, [.expireReasm6 eff.val (keyOf key) owe],
        { expire_key_ok := ?_
          arrival_pre := Or.inr ⟨_,
            { pre_eq := rfl, step := ?_, below := rfl, above := rfl, up := rfl, down := rfl, time := rfl,
              inv := hinv1, entries := reasmV6Stored_filter hinv6 _, now_eq := hnow1, sent4_eq := rfl,
              core := hes.core }⟩
          inv := hinv1
          reasm6 := reasmV6Stored_filter hinv6 _
          count := hes.count
          data_max := hes.data_max
          holding := hes.holding
          config := hcfg1
          now_le := le_of_eq (by rw [hnow1])
          sent4 := rfl
          pre_nil := fun h => by cases h
          reasm_subset := fun e he => (List.mem_filter.mp he).1
          key_unexpired := ?_ }⟩
      · unfold Ip.expire_key
        refine end_bind hfind ?_
        simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
        refine end_bind hexp_ok ?_
        simp only [↓reduceIte]
        rw [hes.end_slot_ok]
      · exact hstep
      · intro r hr
        have := (List.mem_filter.mp hr).2
        simp at this
  · have hidx : idx = s.reasm.count := UScalar.eq_of_val_eq (by omega)
    refine ⟨s, q, [],
      { expire_key_ok := ?_
        arrival_pre := Or.inl ⟨rfl, rfl, rfl⟩
        inv := hinv
        reasm6 := hinv6
        count := rfl
        data_max := rfl
        holding := rfl
        config := rfl
        now_le := heff_ge
        sent4 := rfl
        pre_nil := fun _ => ⟨rfl, rfl⟩
        reasm_subset := fun _ he => he
        key_unexpired := ?_ }⟩
    · unfold Ip.expire_key
      refine end_bind hfind ?_
      simp only [hlt, show ¬ (idx < s.reasm.count) from by scalar_tac, ↓reduceIte]
    · intro r hr
      exact absurd hr (hmiss hidx r)

#print axioms expire_key6_static_spec

theorem expire_key6_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv6 : key.version = .V6)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey6CarriedPost mem c e4 e6 g4 g6 s q live key eff s1 q0 pre := by
  obtain ⟨s1, q0, pre, hk⟩ :=
    expire_key6_static_spec mem c e4 e6 g4 g6 s q hinv hinv6.1
      hunf key hcanon hv6 eff heff_ge heff_lt
  have carried : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q0.reasm :=
    ⟨hk.reasm6, fun input k r member keyV6 => hinv6.2 input k r (hk.reasm_subset (k, r) member) keyV6⟩
  exact ⟨s1, q0, pre, { hk with reasm6 := carried }⟩

end IpLayerV6
