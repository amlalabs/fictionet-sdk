import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Timeout

/-! # `Ip::end_slot` on an IPv4 reassembly

`Ip::end_slot` is the one place a reassembly ends by its deadline: `Ip::expire` calls it for every slot whose
deadline came, and `Ip::expire_key` calls it for the slot of the arriving fragment's key. For a slot with an
IPv4 key it is `Whole.Step.expireReasm4`: the Time Exceeded message is queued when `v4::timed_out` finds room,
and the slot is freed either way. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

private theorem end_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- What an arrival logs ahead of its own event: nothing, or the silent `expire*` event that ended the
reassembly of the arriving fragment's key because its deadline had come (`Ip::expire_key`). -/
def ArrivalPre {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop :=
  (pre = [] ∧ s1 = s ∧ q0 = q) ∨
  (∃ ev0, pre = [ev0] ∧ Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev0 q0 ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev0 = [] ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev0 = [] ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev0 = [] ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev0 = [] ∧
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev0 = some t ∧
    IpInv mem c e4 e6 g4 g6 s1 q0 ∧ s1.host.now.val = t ∧
    q0.sent4 = q.sent4 ∧ q0.errors6 = q.errors6 ∧ s1.host.limit.last = s.host.limit.last)

/-- `Ip::end_slot` on an active slot with an IPv4 key whose reassembly `r_ent` is unfinished and past its
deadline `eff`: one `expireReasm4` step, the slot freed, `IpInv` kept. -/
theorem end_slot4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hunf : ¬ ∃ n z, Finished r_ent n z)
    (hexp_rfc : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val) :
    ∃ h1 r1 owe,
      Ip.end_slot mem s atIdx eff = ok { host := h1, reasm := r1 } ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } ∧
      IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 }
        { q with owed := q.owed ++ owe,
                 reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } ∧
      r1.count = s.reasm.count ∧ r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding ∧
      h1.now.val = eff.val ∧ h1.limit.last = s.host.limit.last ∧
      h1.want_wake = s.host.want_wake ∧ h1.icmp.count = s.host.icmp.count ∧
      h1.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧ (∀ f ∈ owe, f.bytes.length ≤ 1280) ∧
      (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) := by
  let sl := ss.val[atIdx.val]'hvl
  let k := keyOf sl.key
  let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
  obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
  rw [hsl_slot_eq] at hslot_ok
  have hinv_eff : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q :=
    ipInv_with_now hinv eff heff_ge heff_lt
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt_le, hblen, hswfs, hheld_m, huniq⟩ := hinv.reasm.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
    change sl.phase.isActive = true at hsl_act
    rw [hh] at hsl_act; cases hsl_act
  obtain ⟨hvl_f, r1, hfree_ok, hrinv1, hcnt1, hdm1, hhold1⟩ :=
    reasm_free_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx hinv.reasm hat hhold_ne ss hss
  have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
      q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
    have : ss.val[atIdx.val]'hvl_f = sl := rfl
    rw [this, hsl_act]; rfl
  rw [hqr'_eq] at hrinv1
  obtain ⟨r1', hfree_ok', hwf1', _, _, _, hfree_slices⟩ :=
    reasm_free_wf_spec mem s.reasm atIdx hinv.reasm.wf.laws hinv.reasm.wf.dataMaxBound
      hinv.reasm.wf.dataMaxAligned hinv.reasm.wf.holdingBound hat hhold_ne
      ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
  rw [hfree_ok, Result.ok.injEq] at hfree_ok'; subst hfree_ok'
  obtain ⟨ss1, bs1, hss1, hbs1, _⟩ := hwf1'.memSlices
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
      { memLaws := hm.memLaws, cfgEq := hm.cfgEq, cfgOk := hm.cfgOk, pmax := hm.pmax,
        addr4 := hm.addr4, addr6 := hm.addr6, groups4 := hm.groups4, groups6 := hm.groups6,
        last4 := hm.last4, last4Redir := hm.last4Redir, last6 := hm.last6,
        reasm := hrinv1,
        reasmV4Ok := fun k0 r0 hm0 hv40 =>
          hm.reasmV4Ok k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) hv40,
        owed := hm.owed, icmpCountHalf := hm.icmpCountHalf, icmpSize := hm.icmpSize,
        owedOk := hm.owedOk, limit := hm.limit, limit4 := hm.limit4, limitNow := hm.limitNow,
        paths := hm.paths, sent4Atomic := hm.sent4Atomic, heldNone := hm.heldNone, holdNone := by show r1.holding = r1.count; rw [hhold1, hcnt1]; exact hm.holdNone, defaults := hm.defaults, pmtu := hm.pmtu, pmtu4 := hm.pmtu4, acquiring4 := hm.acquiring4,
        frozen := hm.frozen_of rfl rfl hcnt1 rfl hdm1,
        sound := fun k0 r0 hm0 => hm.sound k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1),
        v4Live := fun s0 d0 p0 i0 r0 hm0 =>
          hm.v4Live s0 d0 p0 i0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) }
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
    obtain ⟨h1, owe, hto_ok, hstep, hinv_m, hlim1, hnow1, hww1, hcnt_h1, hlen_h1, hsz_owe⟩ :=
      v4_timed_out_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q
        hinv_eff atIdx eff eff.val hat ss bs hss hbs hvl hgath hhd_pos_n hv4 k r_ent hmem hunf hmatch hexp_rfc
    have hinv1 := hmk_inv h1 { q with owed := q.owed ++ owe } hinv_m rfl
    refine ⟨h1, r1, owe, ?_, hstep, hinv1, hcnt1, hdm1, hhold1, ?_, ?_, hww1, hcnt_h1, hlen_h1, hsz_owe, hslices⟩
    · have hto_ok' : v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff = ok h1 := hto_ok
      have hv4' : sl.key.version = .V4 := hv4
      unfold Ip.end_slot
      rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
      refine end_bind hslot_ok ?_; refine end_bind hb1_ok ?_
      have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
      simp only [hcond_t, ↓reduceIte, hv4']
      exact end_bind hto_ok' (end_bind hfree_ok rfl)
    · rw [hnow1]
    · exact congrArg icmp.Limit.last hlim1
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
        exact Or.inl ((hmatch.gathering hp).2.2.2.2.2.2.2.1.mp hhd0)
    let h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
    have hinv1 := hmk_inv h1 q hinv_eff rfl
    have hk4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by
      dsimp only [k]; unfold keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm4 eff.val k [])
        { q with owed := q.owed ++ [], reasm := qr' } := by
      refine ⟨r_ent, hmem, hk4, hexp_rfc, hunf, Or.inl ⟨rfl, ?_⟩, ?_⟩
      · rcases hab_or_z0 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qr', hhn]
    have hinv1' : IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 }
        { q with owed := q.owed ++ [], reasm := qr' } := by
      simpa only [List.append_nil] using hinv1
    refine ⟨h1, r1, [], ?_, hstep, hinv1', hcnt1, hdm1, hhold1, rfl, rfl, rfl, rfl,
      (by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega), (fun _ h => by cases h), hslices⟩
    unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt]
    refine end_bind hslot_ok ?_; refine end_bind hb1_ok ?_
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact end_bind hfree_ok rfl

/-- `Ip::expire_key` for a key of an IPv4 datagram: the slot of `key`, when its deadline has come, is ended by
one `expireReasm4`; afterwards no reassembly of `key` is past its deadline at `eff`. -/
theorem expire_key4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, Ip.expire_key mem s key eff = ok s1 ∧
      ArrivalPre mem c e4 e6 g4 g6 eff.val s s1 q q0 pre ∧
      IpInv mem c e4 e6 g4 g6 s1 q0 ∧
      s1.reasm.count = s.reasm.count ∧ s1.reasm.data_max = s.reasm.data_max ∧
      s1.reasm.holding = s.reasm.holding ∧ s1.host.config = s.host.config ∧
      s1.host.now.val ≤ eff.val ∧ s1.host.limit.last = s.host.limit.last ∧
      q0.sent4 = q.sent4 ∧ q0.errors6 = q.errors6 ∧
      (∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key)) := by
  obtain ⟨ss, bs, idx, hss, hbs, hfind, hle, hfound, hmiss⟩ :=
    reasm_find_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key hinv.reasm hcanon
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨hvl, r_ent, hact, hkey, hmemq, hmatch⟩ := hfound hlt
    obtain ⟨ss', bs', hvl', b, hss', hbs', hexp_ok, hb_iff, hb_true⟩ :=
      reasm_expired_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm idx eff hinv.reasm hlt
    rw [hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) := by
        intro h; have := hb_iff.mpr h; cases this
      refine ⟨s, q, [], ?_, Or.inl ⟨rfl, rfl, rfl⟩, hinv, rfl, rfl, rfl, rfl, heff_ge, rfl, rfl, rfl, ?_⟩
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
      obtain ⟨r_e2, hmem2, hmatch2, hexp2, _⟩ := hb_true rfl
      have hkey_eq : (ss.val[idx.val]'hvl').key = key := hkey
      have hmem3 : (keyOf (ss.val[idx.val]'hvl').key, r_ent) ∈ q.reasm := by rw [hkey_eq]; exact hmemq
      have hq_eq : r_e2 = r_ent := pairwise_unique_val hinv.reasm.pairwise hmem2 hmem3
      subst hq_eq
      have hv4' : (ss.val[idx.val]'hvl').key.version = .V4 := by rw [hkey_eq]; exact hv4
      obtain ⟨h1, r1, owe, hend, hstep, hinv1, hcnt1, hdm1, hhold1, hnow1, hlim1, _, _, _, _, _⟩ :=
        end_slot4_spec mem c e4 e6 g4 g6 s q hinv idx eff heff_ge heff_lt hlt ss bs hss hbs hvl' hsl_act hv4'
          r_e2 hmem2 hmatch2 (hunf _ hmem2) hexp2
      rw [hkey_eq] at hstep hinv1
      refine ⟨{ host := h1, reasm := r1 }, _, [.expireReasm4 eff.val (keyOf key) owe], ?_,
        Or.inr ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hinv1, hnow1, rfl, rfl, hlim1⟩, hinv1, hcnt1, hdm1,
        hhold1, ?_, le_of_eq hnow1, hlim1, rfl, rfl, ?_⟩
      · unfold Ip.expire_key
        refine end_bind hfind ?_
        simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
        refine end_bind hexp_ok ?_
        simp only [↓reduceIte]
        rw [hend]
      · exact hstep
      · exact hinv1.cfgEq.trans hinv.cfgEq.symm
      · intro r hr
        have := (List.mem_filter.mp hr).2
        simp at this
  · have hidx : idx = s.reasm.count := UScalar.eq_of_val_eq (by omega)
    refine ⟨s, q, [], ?_, Or.inl ⟨rfl, rfl, rfl⟩, hinv, rfl, rfl, rfl, rfl, heff_ge, rfl, rfl, rfl, ?_⟩
    · unfold Ip.expire_key
      refine end_bind hfind ?_
      simp only [hlt, show ¬ (idx < s.reasm.count) from by scalar_tac, ↓reduceIte]
    · intro r hr
      exact absurd hr (hmiss hidx r)

end IpLayerV4
