import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Lemmas.Reassemble.ReasmFind
import IpLayer.Lemmas.Reassemble.ReasmOpenWf

/-! # IP layer proofs: V4 slot lookup

This file: `SlotFor4Gathering`, `SlotFor4Post`, `slot_for_opened`, `v4_slot_for_spec`. When every
slot is in use, `v4.slot_for` has no slot for a new datagram. -/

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
  /-- No slot: the reassembly is kept, and `key` is abandoned, or it is new and every slot is
  in use. -/
  no_slot : idx = r.count → r' = r ∧
      ((∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = true) ∨
       ((∀ q, (keyOf key, q) ∉ qr) ∧ r.count.val ≤ qr.length))
  /-- A slot: the reassembly of `key`, kept or new, is gathered there. -/
  slot : idx.val < r.count.val →
      ∃ qr', ReasmInv mem cfg r' qr' ∧
        ((qr' = qr ∧ ∃ q, (keyOf key, q) ∈ qr ∧ q.abandoned = false) ∨
         ((∀ q, (keyOf key, q) ∉ qr) ∧
          qr' = qr ++ [(keyOf key,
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
      refine ⟨idx, r', {
        run := ?_,
        idx_le := hle',
        count := hcnt',
        data_max := hdm',
        holding := hhold',
        no_slot := fun heq => absurd (heq ▸ hopened) (Nat.lt_irrefl _),
        slot := fun _ => ⟨_, hinv', Or.inr ⟨hfresh, rfl⟩, hgath⟩ }⟩
      unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, hopen]
    · have hidx_eq : idx = r.count := UScalar.eq_of_val_eq (by omega)
      obtain ⟨hr'_eq, hused⟩ := hfull hidx_eq
      subst r'
      refine ⟨idx, r, {
        run := ?_,
        idx_le := hle',
        count := rfl,
        data_max := rfl,
        holding := rfl,
        no_slot := fun _ => ⟨rfl, Or.inr ⟨hfresh, reasm_all_used_le mem cfg r qr hinv hhold (hused hdm_pos)⟩⟩,
        slot := fun h => absurd h hopened }⟩
      unfold v4.slot_for; rw [hfind, bind_ok]
      simp only [hlt, ↓reduceIte, hopen]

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
  · exact (reasm_open_slots laws ran).1

end IpLayerMoves
