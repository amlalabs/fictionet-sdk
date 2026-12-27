import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.SlotCalls

/-! # Opening a reassembly slot by freeing the oldest active entry (`open_oldest`)

This file: `reasm_open_oldest_spec` and `IpLayerMoves.reasm_open_oldest_slots`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem filter_ne_head_of_pairwise {α β : Type} [DecidableEq α] {hd : α × β} {tl : List (α × β)}
    (hpw : (hd :: tl).Pairwise (fun a b => a.1 ≠ b.1)) :
    (hd :: tl).filter (fun e => decide (e.1 ≠ hd.1)) = tl := by
  rw [List.pairwise_cons] at hpw
  simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact List.filter_eq_self.mpr fun e he => decide_eq_true (Ne.symm (hpw.1 e he))

/-- `reasm.Reassembly.open_oldest` when the table is full (`r.count.val ≤ qr.length`) and no slot
is held: frees the oldest active slot (which matches `qr.head` by `turnOrder`), then opens a fresh
gathering slot for `key`, yielding `qr.tail ++ [(keyOf key, empty)]`. -/
theorem reasm_open_oldest_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hhold : r.holding = r.count)
    (hdm_pos : 0 < r.data_max.val) (hcnt_pos : 0 < r.count.val)
    (hfull : r.count.val ≤ qr.length) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr) (hhalf : timeout_ms.val ≤ U64.max / 2) :
    ∃ (idx : Usize) (r1 r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      reasm.Reassembly.open_oldest mem r key now timeout_ms = ok (idx, r') ∧
      idx.val < r.count.val ∧
      r1.count = r.count ∧ r1.data_max = r.data_max ∧ r1.holding = r.holding ∧
      ReasmInv mem cfg r1 qr.tail ∧
      OpenPost mem cfg r1 qr.tail key now timeout_ms idx r' := by
  cases hqr : qr with
  | nil => simp [hqr] at hfull; omega
  | cons hd tl =>
    subst hqr
    obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
    have hss := hsl.slots_ref
    have hbs := hsl.memory_ref
    have hcnt := hsl.count_le
    obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
    obtain ⟨oldIdx, hold_ok, hold_le, hnone, hsome⟩ :=
      reasm_oldest_spec mem r hinv.wf ss hss
    obtain ⟨i0, hi0_slot⟩ := hqr_act hd.1 hd.2 List.mem_cons_self
    have hold_ne_cnt : oldIdx ≠ r.count := by
      intro heq
      have hfalse := hnone heq i0 hi0_slot.lt_count hi0_slot.lt_len
      rw [hi0_slot.active] at hfalse; cases hfalse
    have hold_lt : oldIdx.val < r.count.val := by
      have : oldIdx.val ≠ r.count.val := fun h => hold_ne_cnt (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨hol, hold_act, hold_min⟩ := hsome hold_lt
    obtain ⟨q_old, hmem_old, hm_old⟩ := hact_qr oldIdx.val hold_lt hol hold_act
    obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem hmem_old
    have hp_zero : p = 0 := by
      by_contra hne0
      have hord := hinv.turnOrder ss hss 0 p (by omega) hp_lt i0 oldIdx.val
        hi0_slot.lt_count hold_lt hi0_slot.lt_len hol hi0_slot.active hold_act
        hi0_slot.slot_matches.keyEq.symm (by rw [hp_eq])
      have hle_min := hold_min i0 hi0_slot.lt_count hi0_slot.lt_len hi0_slot.active
      omega
    have hkey_hd : keyOf (ss.val[oldIdx.val]'hol).key = hd.1 := by
      subst hp_zero
      exact (Prod.mk.inj hp_eq).1.symm
    have hhold_ne : r.holding.val ≠ oldIdx.val := by rw [hhold]; omega
    obtain ⟨hol', r1, hfree_post⟩ := reasm_free_spec mem cfg r (hd :: tl) oldIdx hinv hold_lt hhold_ne ss hss
    have hfree_ok := hfree_post.ok_eq
    have hinv1 := hfree_post.inv
    simp only [hold_act, ↓reduceIte, hkey_hd, filter_ne_head_of_pairwise hinv.pairwise] at hinv1
    have hcnt1 := hfree_post.count_eq
    have hdm1 := hfree_post.data_max_eq
    have hhold1 := hfree_post.holding_eq
    have hfresh1 : ∀ q, (keyOf key, q) ∉ tl := fun q hq => hfresh q (List.mem_cons_of_mem hd hq)
    obtain ⟨idx, r', hopen_post⟩ :=
      reasm_open_spec mem cfg r1 tl key now timeout_ms hinv1 hcanon hfresh1 hhalf
    have hdm0 : r.data_max ≠ 0#usize := fun h => by
      have : r.data_max.val = 0 := by rw [h]; rfl
      omega
    have hold_free1 : ∃ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 ∧
        ∃ h : oldIdx.val < ss1.val.length, (ss1.val[oldIdx.val]'h).phase = .Free := by
      obtain ⟨r1', hwf_post⟩ := reasm_free_wf_spec mem r oldIdx hinv.wf.laws hinv.wf.dataMaxBound
        hinv.wf.dataMaxAligned hinv.wf.holdingBound hold_lt hhold_ne
        ⟨ss, bs, hss, hbs, hcnt, hsl.memory_fit, hsl.slot_wf,
          fun i hi _ => hsl.held_iff i hi, hsl.keys_distinct, hsl.turns_valid⟩
      cases Library.ok_inj (hfree_ok.symm.trans hwf_post.ok_eq)
      obtain ⟨ss1, bs1, hsl1⟩ := hwf_post.wf.memSlices
      obtain ⟨_, hlen1, _, hset1, _⟩ := hwf_post.slices_after ss bs ss1 bs1 hss hbs hsl1.slots_ref hsl1.memory_ref
      have hol1 : oldIdx.val < ss1.val.length := by simp only [Slice.length] at hlen1; omega
      refine ⟨ss1, hsl1.slots_ref, hol1, ?_⟩
      have hv := hset1 hol
      have : ss1.val[oldIdx.val]'hol1 = { ss.val[oldIdx.val]'hol with phase := .Free } := by
        simp only [hv, List.getElem_set_self]
      rw [this]
    have hidx_lt : idx.val < r.count.val := by
      by_contra hge
      have hidx_eq : idx = r1.count := UScalar.eq_of_val_eq (by have := hopen_post.le_count; rw [hcnt1] at this ⊢; omega)
      obtain ⟨_, hused⟩ := hopen_post.on_full hidx_eq
      obtain ⟨ss1, hss1, hol1, hfree_slot⟩ := hold_free1
      exact hused (by rw [hdm1]; exact hdm_pos) ss1 hss1 oldIdx.val (by rw [hcnt1]; exact hold_lt) hol1 hfree_slot
    refine ⟨idx, r1, r', ?_, hidx_lt, hcnt1, hdm1, hhold1, hinv1, hopen_post⟩
    unfold reasm.Reassembly.open_oldest
    simp only [hdm0, ↓reduceIte, hold_ok, bind_ok, hold_ne_cnt, hfree_ok]
    exact hopen_post.ok_eq

end Engine

end IpLayerReassemble

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_open_oldest_slots (laws : MemLaws mem) {key : reasm.Key} {setting now : U64} {i : Usize}
    (ran : reasm.Reassembly.open_oldest mem r key now (slotTimeout setting key.version) = ok (i, r')) :
    SlotFound mem setting now key.version r r' i := by
  unfold reasm.Reassembly.open_oldest at ran
  have stay : SlotFound mem setting now key.version r r r.count :=
    ⟨rfl, (SlotsKept.refl _).move _ _ _, fun lt => absurd lt (Nat.lt_irrefl _),
      fun _ => .refl _, Nat.le_refl _⟩
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact stay
  · obtain ⟨old, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact stay
    · obtain ⟨mid, hfree, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨hfree_kept, hfree_cnt⟩ := reasm_free_slots laws hfree
      obtain ⟨hopen_found, _⟩ := reasm_open_slots laws ran
      refine ⟨hopen_found.count.trans hfree_cnt, ?_, fun lt => hopen_found.used (by rw [hfree_cnt]; exact lt),
        fun out => hfree_kept.trans (hopen_found.none_ (by rw [hfree_cnt]; exact out)),
        by rw [← hfree_cnt]; exact hopen_found.within⟩
      intro j slot get used
      rcases hopen_found.moves j slot get used with ⟨mid_slot, mid_read, mid_used, mid_same⟩ | opened
      · obtain ⟨orig, orig_read, orig_same, orig_used⟩ := hfree_kept j mid_slot mid_read
        exact .inl ⟨orig, orig_read, orig_used mid_used, orig_same.trans mid_same⟩
      · exact .inr opened

end IpLayerMoves
