import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.Reassemble.ReasmOldest

/-! # IP layer proofs: V4 slot lookup

This file: `SlotFor4Gathering`, `SlotFor4Post`, `slot_for_opened`, `v4_slot_for_spec`. When every
slot is in use, `v4.slot_for` gives up the slot `oldest` names and opens the new datagram's there. -/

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
    (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly)
    (life : FictionetSpec.Ip.Host.Key → Nat := FictionetSpec.Ip.Host.timeout cfg) : Prop where
  phase_gathering : (ss.val[idx.val]'h).phase = .Gathering
  key_eq : (ss.val[idx.val]'h).key = key
  mem : (keyOf key, q) ∈ qr'
  slot_matches : SlotMatches (life := life) cfg r'.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q

/-- What `v4.slot_for` finds for `key` at `now`: the slot `idx` (`r.count` when there is none)
and the reassembly `r'` after it. -/
structure SlotFor4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (life : FictionetSpec.Ip.Host.Key → Nat := FictionetSpec.Ip.Host.timeout cfg) : Prop where
  run : v4.slot_for mem r key now timeout_ms = ok (idx, r')
  idx_le : idx.val ≤ r.count.val
  count : r'.count = r.count
  data_max : r'.data_max = r.data_max
  holding : r'.holding = r.holding
  /-- No slot: the reassembly is kept, and `key` is abandoned or every slot is in use with no
  reassembly to give up. -/
  no_slot : idx = r.count → r' = r ∧
      ((∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = true) ∨
       ((∀ q, (keyOf key, q) ∉ qr) ∧ r.count.val ≤ qr.length ∧ qr = []))
  /-- A slot: the reassembly of `key`, kept or new, is gathered there; a new one may take the
  place of the reassembly `kv` begun earliest, when every slot was in use. -/
  slot : idx.val < r.count.val →
      ∃ qr', ReasmInv (life := life) mem cfg r' qr' ∧
        ((qr' = qr ∧ ∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = false) ∨
         ((∀ q, (keyOf key, q) ∉ qr) ∧
          qr' = qr ++ [(keyOf key,
            { first := now.val, fragments := [], last := none, zero := none, abandoned := false })]) ∨
         ((∀ q, (keyOf key, q) ∉ qr) ∧ r.count.val ≤ qr.length ∧
          ∃ kv rv, (kv, rv) ∈ qr ∧ (∀ e ∈ qr, rv.first ≤ e.2.first) ∧
          qr' = qr.filter (fun e => decide (e.1 ≠ kv)) ++ [(keyOf key,
            { first := now.val, fragments := [], last := none, zero := none, abandoned := false })])) ∧
        ∀ ss bs,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs →
          ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
            SlotFor4Gathering (life := life) cfg r' qr' key idx ss bs h q

/-- `v4.slot_for` opened slot `idx` of `r` for the fresh `key` (`OpenPost`): `r'` matches `qr` with a
fresh empty entry for `key`, gathered in slot `idx`. -/
theorem slot_for_opened
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) {life : FictionetSpec.Ip.Host.Key → Nat}
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (hinv : ReasmInv (life := life) mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hopen_post : OpenPost (life := life) mem cfg r qr key now timeout_ms idx r') (hlt' : idx.val < r.count.val) :
    ReasmInv (life := life) mem cfg r'
        (qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })]) ∧
      ∀ ss bs,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs →
        ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
          SlotFor4Gathering (life := life) cfg r'
            (qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })])
            key idx ss bs h q := by
  let dl := core.num.U64.saturating_add now timeout_ms
  have hopen := hopen_post.ok_eq
  have hcnt' := hopen_post.count_eq
  have hopen_inv := hopen_post.on_open
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  obtain ⟨_, hinv'⟩ := hopen_inv hlt'
  let qr' := qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })]
  refine ⟨hinv', ?_⟩
  intro ss' bs' hss' hbs'
  obtain ⟨_, hact_qr', hqr_act'⟩ := hinv'.matchSlices ss' bs' hss' hbs'
  obtain ⟨j, hj_lt, hj_vl, hj_act, hj_m⟩ :=
    hqr_act' (keyOf key) { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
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
    obtain ⟨⟨hidx_vl, _⟩, hss'_len, hss'_val⟩ := hss_eq ss ss' hss hss'
    have hidx_vl' : idx.val < ss'.val.length := by rw [← Slice.length, hss'_len]; simpa [Slice.length] using hidx_vl
    have hget_idx : ss'.val[idx.val]'hidx_vl' =
        { phase := .Gathering, key := key, deadline := dl, first := now, timeout_ms := timeout_ms,
          head := 0#usize, zero := 0#usize,
          total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
          cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
          zero_quote := Array.repeat 8#usize 0#u8 } := by
      have := congrArg (fun l => l[idx.val]?) hss'_val
      rw [List.getElem?_eq_getElem hidx_vl', List.getElem?_set_self (by omega)] at this
      exact Option.some.inj this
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


/-- `v4.slot_for` for a key with no slot, once `open` has answered. -/
theorem slot_for_after_open
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (now : U64) (timeout_ms : U64) (found idx : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hfind : reasm.Reassembly.find mem r key = ok found) (hlt : ¬ (found < r.count))
    (hopen : reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r')) :
    v4.slot_for mem r key now timeout_ms =
      if idx < r'.count then ok (idx, r') else
        Aeneas.Std.bind (reasm.Reassembly.oldest mem r') fun oldest =>
          if oldest = r'.count then ok (r'.count, r') else
            Aeneas.Std.bind (reasm.Reassembly.free mem r' oldest) fun gathered2 =>
              reasm.Reassembly.open mem gathered2 key now timeout_ms := by
  unfold v4.slot_for v4.evict_for; rw [hfind, bind_ok]
  simp only [hlt, ↓reduceIte, hopen, bind_ok]
  rfl

/-- Specification of `v4.slot_for` under `ReasmInv`. -/
theorem v4_slot_for_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) {life : FictionetSpec.Ip.Host.Key → Nat}
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now : U64) (timeout_ms : U64)
    (hinv : ReasmInv (life := life) mem cfg r qr) (hcanon : KeyCanonical key)
    (hhold : r.holding = r.count) (hdm_pos : 0 < r.data_max.val)
    (hto : life (keyOf key) = timeout_ms.val) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      SlotFor4Post (life := life) mem cfg r qr key now timeout_ms idx r' := by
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
      reasm_open_spec mem cfg r qr key now timeout_ms hinv hcanon hfresh hto.symm
    have hopen := hopen_post.ok_eq
    have hle' := hopen_post.le_count
    have hcnt' := hopen_post.count_eq
    have hdm' := hopen_post.data_max_eq
    have hhold' := hopen_post.holding_eq
    have hfull := hopen_post.on_full
    let fresh : FictionetSpec.Ip.Host.Reassembly :=
      { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
    by_cases hopened : idx.val < r.count.val
    · have hidx_lt : idx < r'.count := by show idx.val < r'.count.val; rw [hcnt']; exact hopened
      obtain ⟨hinv', hgath⟩ := slot_for_opened mem cfg r qr key now timeout_ms hinv hcanon hfresh
        idx r' hopen_post hopened
      refine ⟨idx, r', {
        run := ?_,
        idx_le := hle',
        count := hcnt',
        data_max := hdm',
        holding := hhold',
        no_slot := fun heq => absurd (heq ▸ hopened) (Nat.lt_irrefl _),
        slot := fun _ => ⟨_, hinv', Or.inr (Or.inl ⟨hfresh, rfl⟩), hgath⟩ }⟩
      rw [slot_for_after_open mem r key now timeout_ms found idx r' hfind hlt hopen]
      simp only [hidx_lt, ↓reduceIte]
    · -- Every slot is in use: `oldest` names the slot to give up, if any.
      have hidx_eq : idx = r.count := UScalar.eq_of_val_eq (by omega)
      obtain ⟨hr'_eq, hused_all⟩ := hfull hidx_eq
      have hrun_open := slot_for_after_open mem r key now timeout_ms found idx r' hfind hlt hopen
      subst r'
      have hused := hused_all hdm_pos
      have hle_qr : r.count.val ≤ qr.length := reasm_all_used_le mem cfg r qr hinv hhold hused
      have hnot_lt : ¬ (idx < r.count) := by rw [hidx_eq]; exact lt_irrefl _
      obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
      have hss1 := hsl.slots_ref
      have hbs1 := hsl.memory_ref
      have hcnt_le := hsl.count_le
      have hheld_m := hsl.held_iff
      obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss1 hbs1
      have hvl : ∀ j, j < r.count.val → j < ss.val.length := by
        intro j hj; simp only [Slice.length] at hcnt_le; omega
      obtain ⟨old, hold_run, hold_res⟩ := reasm_oldest_spec mem r ss hss1 hcnt_le
      rcases hold_res with ⟨hold_eq, hnone⟩ | ⟨hb, hold_lt, hold_act, hmin⟩
      · -- No slot to give up: then there is no slot at all.
        have hqr_nil : qr = [] := by
          cases hqr : qr with
          | nil => rfl
          | cons e rest =>
            exfalso
            obtain ⟨i, hslot⟩ := hqr_act e.1 e.2 (by rw [hqr]; exact List.mem_cons_self)
            have := hnone i hslot.lt_len hslot.lt_count
            rw [hslot.active] at this; cases this
        refine ⟨r.count, r, {
          run := ?_,
          idx_le := le_refl _,
          count := rfl,
          data_max := rfl,
          holding := rfl,
          no_slot := fun _ => ⟨rfl, Or.inr ⟨hfresh, hle_qr, hqr_nil⟩⟩,
          slot := fun h => by omega }⟩
        rw [hrun_open]
        simp only [hnot_lt, ↓reduceIte]
        rw [hold_run, bind_ok]
        simp [hold_eq]
      · -- Give up slot `old` and open the new datagram's.
        have hold_vl : old.val < ss.val.length := hb
        let sl := ss.val[old.val]'hold_vl
        obtain ⟨q_old, hq_old_mem, hq_old_m⟩ := hact_qr old.val hold_lt hold_vl hold_act
        have hhold_ne : r.holding.val ≠ old.val := by rw [hhold]; omega
        obtain ⟨hvl_f, r1, hfree_post⟩ :=
          reasm_free_spec mem cfg r qr old hinv hold_lt hhold_ne ss hss1
        have hfree_ok := hfree_post.ok_eq
        have hcnt1 := hfree_post.count_eq
        have hdm1 := hfree_post.data_max_eq
        have hhold1 := hfree_post.holding_eq
        let kv := keyOf sl.key
        let qr1 := qr.filter (fun e => decide (e.1 ≠ kv))
        have hrinv1 : ReasmInv (life := life) mem cfg r1 qr1 := by
          have h := hfree_post.inv
          have hsl_act : (ss.val[old.val]'hvl_f).phase.isActive = true := hold_act
          simp only [hsl_act, ↓reduceIte] at h
          exact h
        have hfresh1 : ∀ q, (keyOf key, q) ∉ qr1 := by
          intro q hm; exact hfresh q (List.mem_filter.mp hm).1
        -- The slot freed is `Free` in `r1`.
        obtain ⟨r1', hfree_wf⟩ :=
          reasm_free_wf_spec mem r old hinv.wf.laws hinv.wf.dataMaxBound
            hinv.wf.dataMaxAligned hinv.wf.holdingBound hold_lt hhold_ne
            ⟨ss, bs, hss1, hbs1, hcnt_le, hsl.memory_fit, hsl.slot_wf,
              fun i hi _ => hheld_m i hi, hsl.keys_distinct⟩
        have hfree_ok' := hfree_wf.ok_eq
        rw [hfree_ok, Result.ok.injEq] at hfree_ok'; subst hfree_ok'
        obtain ⟨ss1, bs1, hsl1⟩ := hfree_wf.wf.memSlices
        obtain ⟨_, _, _, hss1_set, _⟩ :=
          hfree_wf.slices_after ss bs ss1 bs1 hss1 hbs1 hsl1.slots_ref hsl1.memory_ref
        have hss1_val := hss1_set hold_vl
        obtain ⟨idx2, r2, hopen2_post⟩ :=
          reasm_open_spec mem cfg r1 qr1 key now timeout_ms hrinv1 hcanon hfresh1 hto.symm
        have hopen2 := hopen2_post.ok_eq
        have hcnt2 := hopen2_post.count_eq
        have hopened2 : idx2.val < r1.count.val := by
          by_contra hge
          have heq2 : idx2 = r1.count := UScalar.eq_of_val_eq (by have := hopen2_post.le_count; omega)
          have hall := (hopen2_post.on_full heq2).2 (by rw [hdm1]; exact hdm_pos) ss1 hsl1.slots_ref
            old.val (by rw [hcnt1]; exact hold_lt)
            (by rw [hss1_val, List.length_set]; exact hold_vl)
          apply hall
          simp only [hss1_val, List.getElem_set_self]
        obtain ⟨hinv2, hgath2⟩ := slot_for_opened mem cfg r1 qr1 key now timeout_ms hrinv1 hcanon
          hfresh1 idx2 r2 hopen2_post hopened2
        have hold_ne : ¬ (old = r.count) := fun h => by rw [h] at hold_lt; exact lt_irrefl _ hold_lt
        refine ⟨idx2, r2, {
          run := ?_,
          idx_le := by have := hopen2_post.le_count; rw [hcnt1] at this; exact this,
          count := hcnt2.trans hcnt1,
          data_max := hopen2_post.data_max_eq.trans hdm1,
          holding := hopen2_post.holding_eq.trans hhold1,
          no_slot := fun heq => by
            exfalso; rw [hcnt1] at hopened2; rw [heq] at hopened2; exact lt_irrefl _ hopened2,
          slot := fun _ => ⟨_, hinv2, Or.inr (Or.inr ⟨hfresh, hle_qr, kv, q_old, ?_, ?_, rfl⟩), hgath2⟩ }⟩
        · rw [hrun_open]
          simp only [hnot_lt, ↓reduceIte]
          rw [hold_run, bind_ok]
          simp only [hold_ne, ↓reduceIte]
          rw [hfree_ok, bind_ok]
          exact hopen2
        · exact hq_old_mem
        · intro e he
          obtain ⟨j, hslot⟩ := hqr_act e.1 e.2 he
          have hj_first := hslot.slot_matches.firstEq
          have hold_first := hq_old_m.firstEq
          have := hmin j hslot.lt_len hslot.lt_count hslot.active
          omega

end IpLayerV4
