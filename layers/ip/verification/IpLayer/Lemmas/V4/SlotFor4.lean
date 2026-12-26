import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Lemmas.Reassemble.ReasmFind
import IpLayer.Lemmas.Reassemble.ReasmOpenOldest

/-! # IP layer proofs: V4 slot lookup

This file: `SlotFor4Gathering`, `SlotFor4Post`, `slot_for_opened`, `v4_slot_for_spec`. When every
slot is in use, `v4.slot_for` gives up the oldest incomplete datagram to open a place for a new
one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The slot `idx` of `ss` gathers the reassembly `q` of `key`, kept in `qr'`. -/
structure SlotFor4Gathering (cfg : HostConfig) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr' : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (idx : Usize) (ss : Slice reasm.Slot) (bs : Slice U8)
    (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  phase_gathering : (ss.val[idx.val]'h).phase = .Gathering
  key_eq : (ss.val[idx.val]'h).key = key
  mem : (keyOf key, q) ∈ qr'
  slot_matches : SlotMatches cfg r'.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q

/-- What `v4.slot_for` finds for `key` at `now`: the slot `idx` (`r.count` when there is none)
and the reassembly `r'` after it. -/
structure SlotFor4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.slot_for mem r key now timeout_ms = ok (idx, r')
  idx_le : idx.val ≤ r.count.val
  count : r'.count = r.count
  data_max : r'.data_max = r.data_max
  holding : r'.holding = r.holding
  /-- No slot: the reassembly is kept, and `key` is abandoned (or the table has zero slots). -/
  no_slot : idx = r.count → r' = r ∧
      ((∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = true) ∨ r.count.val = 0)
  /-- A slot: the reassembly of `key`, kept or new (evicting the oldest if the table was full),
  is gathered there. -/
  slot : idx.val < r.count.val →
      ∃ qr', ReasmInv mem cfg r' qr' ∧
        ((qr' = qr ∧ ∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = false) ∨
         ((∀ q, (keyOf key, q) ∉ qr) ∧
          qr' = (if r.count.val ≤ qr.length then qr.tail else qr) ++ [(keyOf key,
            { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })])) ∧
        ∀ ss bs,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs →
          ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
            SlotFor4Gathering cfg r' qr' key idx ss bs h q

/-- `v4.slot_for` opened slot `idx` of `r` for the fresh `key` (`OpenPost`): `r'` matches `qr` with a
fresh empty entry for `key`, gathered in slot `idx`. -/
theorem slot_for_opened
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hopen_post : OpenPost mem cfg r qr key now timeout_ms idx r') (hlt' : idx.val < r.count.val) :
    ReasmInv mem cfg r'
        (qr ++ [(keyOf key, { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })]) ∧
      ∀ ss bs,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs →
        ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
          SlotFor4Gathering cfg r'
            (qr ++ [(keyOf key, { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })])
            key idx ss bs h q := by
  let dl := core.num.U64.saturating_add now timeout_ms
  have hopen := hopen_post.ok_eq
  have hcnt' := hopen_post.count_eq
  have hopen_inv := hopen_post.on_open
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  obtain ⟨_, hinv'⟩ := hopen_inv hlt'
  let qr' := qr ++ [(keyOf key, { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })]
  refine ⟨hinv', ?_⟩
  intro ss' bs' hss' hbs'
  obtain ⟨_, hact_qr', hqr_act'⟩ := hinv'.matchSlices ss' bs' hss' hbs'
  obtain ⟨j, hj_lt, hj_vl, hj_act, hj_m⟩ :=
    hqr_act' (keyOf key) { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false }
      (List.mem_append_right _ List.mem_cons_self)
  have hj_eq : j = idx.val := by
    -- Only `idx` can have key `key` in `r'` because `idx` was opened with `key`!
    obtain ⟨ss0, bs0, hsl0⟩ := hinv'.wf.memSlices
    have hss0 := hsl0.slots_ref
    have hbs0 := hsl0.memory_ref
    have hcnt0 := hsl0.count_le
    have huniq0 := hsl0.keys_distinct
    rw [hss', Result.ok.injEq] at hss0; subst hss0
    rw [hbs', Result.ok.injEq] at hbs0; subst hbs0
    -- Check `ss'.val[idx.val]` has key `key` via `reasm_open_wf_spec` or `keyOf_inj`!
    have hkj : (ss'.val[j]'hj_vl).key = key := keyOf_inj hj_m.keyCanon hcanon hj_m.keyEq.symm
    by_contra hne
    -- If `j ≠ idx.val`, then in `r'`, `ss'.val[j]` is active with key `key`, which is impossible if `ss'.val[idx.val]` also has key `key`!
    -- Actually we already have `j` matching `(keyOf key, ...)`, wait: we need `idx.val` itself!
    -- Get `ss'.val[idx.val]` from `reasm_open_wf_spec`:
    obtain ⟨idx2, r2, hopen_post⟩ :=
      reasm_open_wf_spec mem r key now timeout_ms dl rfl hinv.wf hcanon (fun ss1 hss1 j1 hj1 hjl1 hact1 heq1 => by
        rw [hss, Result.ok.injEq] at hss1; subst hss1
        obtain ⟨_, hact_qr0, _⟩ := hinv.matchSlices ss bs hss hbs
        obtain ⟨q1, hm1, _⟩ := hact_qr0 j1 hj1 hjl1 hact1
        rw [heq1] at hm1; exact hfresh q1 hm1)
    have hopen2 := hopen_post.ok_eq
    have hroom2 := hopen_post.on_open
    rw [hopen, Result.ok.injEq, Prod.mk.injEq] at hopen2
    obtain ⟨rfl, rfl⟩ := hopen2
    obtain ⟨_, _, hss_eq⟩ := hroom2 hlt'
    obtain ⟨⟨hidx_vl, _⟩, hss'_len, hidx_eq, _, _, _⟩ := hss_eq ss ss' hss hss'
    have hidx_vl' : idx.val < ss'.val.length := by rw [← Slice.length, hss'_len]; simpa [Slice.length] using hidx_vl
    obtain ⟨hget_idx, _⟩ := hidx_eq hidx_vl'
    have hidx_act : (ss'.val[idx.val]'hidx_vl').phase.isActive = true := by rw [hget_idx]; rfl
    have hidx_key : (ss'.val[idx.val]'hidx_vl').key = key := by rw [hget_idx]
    exact huniq0 j idx.val hj_lt (by rw [hcnt']; exact hlt') hne hj_act hidx_act (hkj.trans hidx_key.symm)
  subst hj_eq
  have hj_ph : (ss'.val[idx.val]'hj_vl).phase = .Gathering := by
    rcases hj_m.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
    · exact hg
    · cases hab
  exact ⟨hj_vl, _, {
    phase_gathering := hj_ph
    key_eq := keyOf_inj hj_m.keyCanon hcanon hj_m.keyEq.symm
    mem := List.mem_append_right _ List.mem_cons_self
    slot_matches := hj_m }⟩


/-- Specification of `v4.slot_for` under `ReasmInv`. -/
theorem v4_slot_for_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hhold : r.holding = r.count) (hdm_pos : 0 < r.data_max.val)
    (hhalf : timeout_ms.val ≤ U64.max / 2) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      SlotFor4Post mem cfg r qr key now timeout_ms idx r' := by
  obtain ⟨ss, bs, found, hfind_post⟩ :=
    reasm_find_spec mem cfg r qr key hinv hcanon
  have hss := hfind_post.slots_ref
  have hbs := hfind_post.memory_ref
  have hfind := hfind_post.ok_eq
  have hle := hfind_post.le_count
  have hfound := hfind_post.found
  have hmiss := hfind_post.missing
  by_cases hlt : found < r.count
  · have hltv : found.val < r.count.val := by scalar_tac
    obtain ⟨hvl, q0, hact, hkeq, hmem, hm⟩ := hfound hltv
    obtain ⟨sl, hsl, hslv⟩ := ok_of_spec (Slice.index_usize_spec ss found (by simpa [Slice.length] using hvl))
    have hsl_eq : sl = ss.val[found.val]'hvl := hslv
    cases hph : sl.phase with
    | Free =>
      rw [← hsl_eq, hph] at hact; cases hact
    | Held =>
      rw [← hsl_eq, hph] at hact; cases hact
    | Abandoned =>
      have hab : q0.abandoned = true := by
        rcases hm.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
        · rw [← hsl_eq, hph] at hg; cases hg
        · exact hab
      refine ⟨r.count, r, {
        run := ?_,
        idx_le := le_refl _,
        count := rfl,
        data_max := rfl,
        holding := rfl,
        no_slot := fun _ => ⟨rfl, Or.inl ⟨q0, hmem, hab⟩⟩,
        slot := fun h => by omega }⟩
      unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, hss, hsl, bind_ok, hph]
    | Gathering =>
      have hnab : q0.abandoned = false := by
        rcases hm.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
        · exact hab
        · rw [← hsl_eq, hph] at hab; cases hab
      refine ⟨found, r, {
        run := ?_,
        idx_le := hle,
        count := rfl,
        data_max := rfl,
        holding := rfl,
        no_slot := fun heq => absurd (heq ▸ hltv) (Nat.lt_irrefl _),
        slot := fun _ => ?_ }⟩
      · unfold v4.slot_for; rw [hfind, bind_ok]
        simp only [hlt, ↓reduceIte, hss, hsl, bind_ok, hph, Bool.false_eq_true]
      · refine ⟨qr, hinv, Or.inl ⟨rfl, q0, hmem, hnab⟩, ?_⟩
        intro ss' bs' hss' hbs'
        rw [hss, Result.ok.injEq] at hss'; subst hss'
        rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
        exact ⟨hvl, q0, {
          phase_gathering := by rw [← hsl_eq]; exact hph
          key_eq := hkeq
          mem := hmem
          slot_matches := hm }⟩
  · have hnotlt : ¬ found.val < r.count.val := fun h => hlt (by scalar_tac)
    have heq_cnt : found = r.count := UScalar.eq_of_val_eq (by omega)
    have hfresh := hmiss heq_cnt
    obtain ⟨idx, r', hopen_post⟩ :=
      reasm_open_spec mem cfg r qr key now timeout_ms hinv hcanon hfresh hhalf
    have hopen := hopen_post.ok_eq
    have hle' := hopen_post.le_count
    have hcnt' := hopen_post.count_eq
    have hdm' := hopen_post.data_max_eq
    have hhold' := hopen_post.holding_eq
    have hfull := hopen_post.on_full
    by_cases hopened : idx.val < r.count.val
    · have hidx_lt : idx < r'.count := by show idx.val < r'.count.val; rw [hcnt']; exact hopened
      obtain ⟨hinv', hgath⟩ := slot_for_opened mem cfg r qr key now timeout_ms hinv hcanon hfresh
        idx r' hopen_post hopened
      have hnot_full : ¬ (r.count.val ≤ qr.length) := by
        obtain ⟨ss1, bs1, hsl1⟩ := hinv'.wf.memSlices
        obtain ⟨_, _, slot_of⟩ := hinv'.matchSlices ss1 bs1 hsl1.slots_ref hsl1.memory_ref
        let qr1 : List (Key × Reassembly) := qr ++ [(keyOf key,
          { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })]
        have distinct : (qr1.map Prod.fst).Nodup := List.pairwise_map.mpr hinv'.pairwise
        have inside : qr1.map Prod.fst ⊆ (ss1.val.take r'.count.val).map (fun sl => keyOf sl.key) := by
          intro k hk
          obtain ⟨⟨k', q⟩, hm, rfl⟩ := List.mem_map.mp hk
          obtain ⟨i, hi⟩ := slot_of k' q hm
          exact List.mem_map.mpr ⟨_, List.mem_take_iff_getElem.mpr
            ⟨i, Nat.lt_min.mpr ⟨hi.lt_count, hi.lt_len⟩, rfl⟩, hi.slot_matches.keyEq.symm⟩
        have hle_len := (List.subperm_of_subset distinct inside).length_le
        rw [List.length_map, List.length_map, List.length_take, List.length_append, List.length_singleton, hcnt'] at hle_len
        have := Nat.le_trans hle_len (Nat.min_le_left _ _)
        omega
      refine ⟨idx, r', {
        run := ?_,
        idx_le := hle',
        count := hcnt',
        data_max := hdm',
        holding := hhold',
        no_slot := fun heq => absurd (heq ▸ hopened) (Nat.lt_irrefl _),
        slot := fun _ => ⟨_, hinv', Or.inr ⟨hfresh, by simp [hnot_full]⟩, hgath⟩ }⟩
      unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, hopen, bind_ok]
      show (if idx < r'.count then ok (idx, r') else reasm.Reassembly.open_oldest mem r' key now timeout_ms) = _
      simp only [hidx_lt, ↓reduceIte]
    · have hidx_eq : idx = r.count := UScalar.eq_of_val_eq (by omega)
      have hnot_lt : ¬ (idx < r'.count) := by show ¬ (idx.val < r'.count.val); rw [hcnt']; omega
      obtain ⟨hr'_eq, hused⟩ := hfull hidx_eq
      subst r'
      have hfull_le : r.count.val ≤ qr.length := reasm_all_used_le mem cfg r qr hinv hhold (hused hdm_pos)
      by_cases hcnt0 : r.count.val = 0
      · have hrun_oo : reasm.Reassembly.open_oldest mem r key now timeout_ms = ok (r.count, r) := by
          obtain ⟨ss0, bs0, hsl0⟩ := hinv.wf.memSlices
          obtain ⟨oldIdx, hold_ok, hold_le, _, _⟩ := reasm_oldest_spec mem r hinv.wf ss0 hsl0.slots_ref
          have hold_eq : oldIdx = r.count := UScalar.eq_of_val_eq (by omega)
          have hdm0 : r.data_max ≠ 0#usize := fun h => by have : r.data_max.val = 0 := (by rw [h]; scalar_tac); omega
          unfold reasm.Reassembly.open_oldest
          simp only [hdm0, ↓reduceIte, hold_ok, bind_ok, hold_eq]
        refine ⟨r.count, r, {
          run := ?_,
          idx_le := le_refl _,
          count := rfl,
          data_max := rfl,
          holding := rfl,
          no_slot := fun _ => ⟨rfl, Or.inr hcnt0⟩,
          slot := fun h => by omega }⟩
        unfold v4.slot_for; rw [hfind, bind_ok]
        simp only [hlt, ↓reduceIte, hopen, bind_ok]
        show (if idx < r.count then ok (idx, r) else reasm.Reassembly.open_oldest mem r key now timeout_ms) = _
        simp only [hnot_lt, ↓reduceIte]
        exact hrun_oo
      · have hcnt_pos : 0 < r.count.val := by omega
        obtain ⟨idx2, r1, r2, hoo_ok, hidx2_lt, hcnt1, hdm1, hhold1, hinv1, hopen1⟩ :=
          reasm_open_oldest_spec mem cfg r qr key now timeout_ms hinv hhold hdm_pos hcnt_pos hfull_le
            hcanon hfresh hhalf
        have hfresh1 : ∀ q, (keyOf key, q) ∉ qr.tail := fun q hq => by
          cases hqr : qr with
          | nil => rw [hqr] at hq; cases hq
          | cons hd tl => rw [hqr, List.tail_cons] at hq; exact hfresh q (hqr ▸ List.mem_cons_of_mem hd hq)
        obtain ⟨hinv2, hgath2⟩ := slot_for_opened mem cfg r1 qr.tail key now timeout_ms hinv1 hcanon hfresh1
          idx2 r2 hopen1 (by rw [hcnt1]; exact hidx2_lt)
        refine ⟨idx2, r2, {
          run := ?_,
          idx_le := Nat.le_of_lt hidx2_lt,
          count := hopen1.count_eq.trans hcnt1,
          data_max := hopen1.data_max_eq.trans hdm1,
          holding := hopen1.holding_eq.trans hhold1,
          no_slot := fun heq => absurd (heq ▸ hidx2_lt) (Nat.lt_irrefl _),
          slot := fun _ => ⟨_, hinv2, Or.inr ⟨hfresh, by simp [hfull_le]⟩, hgath2⟩ }⟩
        unfold v4.slot_for; rw [hfind, bind_ok]
        simp only [hlt, ↓reduceIte, hopen, bind_ok]
        show (if idx < r.count then ok (idx, r) else reasm.Reassembly.open_oldest mem r key now timeout_ms) = _
        simp only [hnot_lt, ↓reduceIte]
        exact hoo_ok

end IpLayerV4

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem v4_slot_for_slots (laws : MemLaws mem) {key : reasm.Key} {setting now : U64} {i : Usize}
    (ran : v4.slot_for mem r key now (slotTimeout setting key.version) = ok (i, r')) :
    SlotFound mem setting now key.version r r' i := by
  unfold v4.slot_for at ran
  obtain ⟨found, hit, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · rename_i inside
    have inside : found.val < r.count.val := inside
    have used := reasm_find_used hit (fun same => absurd (same ▸ inside) (Nat.lt_irrefl _))
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    · exact ⟨rfl, (SlotsKept.refl _).move _ _ _, fun lt => absurd lt (Nat.lt_irrefl _),
        fun _ => .refl _, Nat.le_refl _⟩
    · exact ⟨rfl, (SlotsKept.refl _).move _ _ _, fun _ => used, fun _ => .refl _,
        Nat.le_of_lt inside⟩
  · obtain ⟨⟨atIdx, mid⟩, hopen, ran2⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran2
    obtain ⟨hopen_found, hopen_none⟩ := reasm_open_slots laws hopen
    split at ran2
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran2
      exact hopen_found
    · rename_i hnotlt
      have hmid_eq : mid = r := hopen_none (by rw [← hopen_found.count]; exact hnotlt)
      subst hmid_eq
      exact reasm_open_oldest_slots laws ran2

end IpLayerMoves
