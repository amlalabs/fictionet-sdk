import IpLayerReassembleSlotOps
import IpLayerReassembleNew

/-! # Reassembly: `open`

A free slot opened for a key: none when the data area is empty or no page
is free (a fragment that would need one is dropped). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The slot `open` writes. -/
def openSlot (key : reasm.Key) (now timeout_ms deadline : U64) : reasm.Slot :=
  { reasm.FREE with phase := .Gathering, key := key, deadline := deadline, first := now, timeout_ms := timeout_ms }

theorem free_head : reasm.FREE.head.val = 0 := by unfold reasm.FREE; rfl
theorem free_zero : reasm.FREE.zero.val = 0 := by unfold reasm.FREE; rfl
theorem free_total : reasm.FREE.total = reasm.UNKNOWN := by unfold reasm.FREE; rfl
theorem free_ecn : reasm.FREE.ecn.val = 0 := by unfold reasm.FREE; rfl

theorem openSlot_wf {dm pages : Nat} {bs : Slice U8} {key : reasm.Key} {now t d : U64}
    (hcanon : KeyCanonical key) : SlotWf dm bs pages (openSlot key now t d) where
  chain := chain_noPage (sl := openSlot key now t d) free_pages_val
  pagesLt := by rw [pagesOf_noPage (sl := openSlot key now t d) free_pages_val]; intro p hp; cases hp
  sorted := by rw [pagesOf_noPage (sl := openSlot key now t d) free_pages_val]; exact List.Pairwise.nil
  indexFits := by rw [pagesOf_noPage (sl := openSlot key now t d) free_pages_val]; intro p hp; cases hp
  marks01 := by rw [pagesOf_noPage (sl := openSlot key now t d) free_pages_val]; intro p hp; cases hp
  inactiveEmpty := fun h => (nomatch h)
  reachBound := by show reasm.FREE.reach.val ≤ dm; rw [free_reach]; exact Nat.zero_le _
  headBound := fun _ => by show reasm.FREE.head.val ≤ 128; rw [free_head]; omega
  zeroBound := fun _ => by show reasm.FREE.zero.val ≤ reasm.FREE.reach.val; rw [free_zero]; omega
  tailClean := fun _ b _ => by
    unfold slotMark; rw [show pagesOf bs.val dm (openSlot key now t d) = [] from
      pagesOf_noPage free_pages_val]; rfl
  keyCanon := fun _ => hcanon
  totalBound := fun _ => Or.inl free_total

theorem openSlot_mark {bs : List U8} {dm : Nat} {key : reasm.Key} {now t d : U64} (b : Nat) :
    slotMark bs dm (openSlot key now t d) b = false := by
  unfold slotMark; rw [show pagesOf bs dm (openSlot key now t d) = [] from
    pagesOf_noPage free_pages_val]; rfl

theorem reasm_open_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (key : reasm.Key)
    (now timeout_ms deadline : U64)
    (hdlEq : core.num.U64.saturating_add now timeout_ms = deadline)
    (hwf : ReasmWf mem r) (hcanon : KeyCanonical key)
    (hfresh : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.memory = r.memory ∧ r'.pages = r.pages ∧ r'.free_pages = r.free_pages ∧
      r'.assembled = r.assembled ∧
      ReasmWf mem r' ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → 0 < r.free_pages.val → ∀ ss,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧ 0 < r.free_pages.val ∧
        r'.earliest.val = min r.earliest.val (slotWake deadline) ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          (∃ h : idx.val < ss.val.length, (ss.val[idx.val]'h).phase = .Free) ∧
          ss'.length = ss.length ∧
          ss'.val = ss.val.set idx.val (openSlot key now timeout_ms deadline)) := by
  unfold reasm.Reassembly.open
  simp only [lift, bind_ok, hdlEq]
  by_cases hz : (r.data_max = 0#usize || r.free_pages = 0#usize) = true
  · refine ⟨r.count, r, by simp only [hz, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hwf, fun _ => ⟨rfl, fun hpos hfp => ?_⟩, fun h => by omega⟩
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with h | h
    · have : r.data_max.val = 0 := by rw [h]; rfl
      omega
    · have : r.free_pages.val = 0 := by rw [h]; rfl
      omega
  · have hz' : (r.data_max = 0#usize || r.free_pages = 0#usize) = false := by
      simpa using hz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
    have hdm_pos : 0 < r.data_max.val := by
      have : r.data_max.val ≠ 0 := fun e => hz.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    have hfp_pos : 0 < r.free_pages.val := by
      have : r.free_pages.val ≠ 0 := fun e => hz.2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨ss, bs, hss, hbs, hm⟩ := hwf.memSlices
    obtain ⟨idx, hff, hidx_le, hfree, hall⟩ := reasm_first_free_spec mem r hwf ss hss
    simp only [hz', Bool.false_eq_true, ↓reduceIte, hff, bind_ok]
    by_cases hfull : idx = r.count
    · refine ⟨r.count, r, by simp only [hfull, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hwf, fun _ => ⟨rfl, fun _ _ ss' hss' j hj hjl => ?_⟩, fun h => by omega⟩
      rw [hss, Result.ok.injEq] at hss'; subst hss'
      exact hall hfull j hj hjl
    · have hidx_lt : idx.val < r.count.val := by
        have : idx.val ≠ r.count.val := fun e => hfull (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨hidx_vl, hidx_free⟩ := hfree hidx_lt
      obtain ⟨back, hmut, hix, hset⟩ := slot_mut_ok hwf hss idx hidx_vl
      let newSlot := openSlot key now timeout_ms deadline
      obtain ⟨hss', hss'v⟩ := hset newSlot
      have hwake_ex : ∃ w : U64,
          (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) = ok w ∧
          w.val = slotWake deadline := by
        by_cases hdm : deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let earliest' : U64 := if w < r.earliest then w else r.earliest
      have hearl_val : earliest'.val = min r.earliest.val (slotWake deadline) := by
        dsimp only [earliest']
        split_ifs with hltw
        · have : w.val < r.earliest.val := by scalar_tac
          rw [hwv] at this ⊢; omega
        · have : r.earliest.val ≤ w.val := by scalar_tac
          rw [hwv] at this; omega
      let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
        { r with slots := back (ss.set idx newSlot), earliest := earliest' }
      have hwf' : ReasmWf mem r' := by
        refine ReasmWf.setSlot hwf rfl rfl rfl rfl rfl rfl rfl ss (ss.set idx newSlot) hss hss' idx.val
          hidx_lt newSlot hss'v (fun _ _ => openSlot_wf hcanon) ?_ ?_ (fun h => ?_)
        · refine ⟨fun h => (nomatch h), fun h => ?_⟩
          have := (hm.heldIff idx.val hidx_lt (by omega)).mpr h
          rw [hidx_free] at this; cases this
        · intro _ j hj hjl hne hact
          exact hfresh ss hss j hj hjl hact
        · have hwf_i := hm.slots idx.val hidx_lt
          apply UScalar.eq_of_val_eq
          show reasm.FREE.pages.val = _
          rw [free_pages_val, hwf_i.inactiveEmpty (by rw [hidx_free]; rfl)]
      refine ⟨idx, r', ?_, hidx_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwf', fun h => absurd h hfull, ?_⟩
      · simp only [hfull, ↓reduceIte, hmut, bind_ok, uncurry_apply_pair, hix, hw]
        by_cases hlt : w < r.earliest
        · simp only [hlt, ↓reduceIte, r', earliest']; rfl
        · simp only [hlt, ↓reduceIte, r', earliest']; rfl
      · intro _
        refine ⟨hdm_pos, hfp_pos, hearl_val, ?_⟩
        intro ss1 ss1' h1 h1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hss', Result.ok.injEq] at h1'; subst h1'
        exact ⟨⟨hidx_vl, hidx_free⟩, by simp only [Slice.length, hss'v, List.length_set], hss'v⟩

theorem reasm_all_used_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) (hhold : r.holding = r.count)
    (hused : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free) :
    r.count.val ≤ qr.length := by
  obtain ⟨ss, bs, hss, hbs, hm0⟩ := hinv.wf.memSlices
  have hcnt : r.count.val ≤ ss.length := hm0.countLe
  have hswfs := hm0.slots
  have huniq := hm0.keysDistinct
  have hheld : ∀ j (hj : j < r.count.val), _ := fun j hj => hm0.heldIff j hj (by omega)
  obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  have hvl : ∀ j, j < r.count.val → j < ss.val.length := by
    intro j hj; simp only [Slice.length] at hcnt; omega
  have hactive : ∀ j (hj : j < r.count.val), (ss.val[j]'(hvl j hj)).phase.isActive = true := by
    intro j hj
    have hnf := hused ss hss j hj (hvl j hj)
    have hnh : (ss.val[j]'(hvl j hj)).phase ≠ .Held := by
      intro hh
      have := (hheld j hj).mp hh
      rw [hhold] at this; omega
    cases hp : (ss.val[j]'(hvl j hj)).phase with
    | Free => exact absurd hp hnf
    | Held => exact absurd hp hnh
    | Gathering => rfl
    | Abandoned => rfl
  let L : List FictionetSpec.Ip.Host.Key :=
    (List.range r.count.val).attach.map (fun j => keyOf (ss.val[j.1]'(hvl j.1 (List.mem_range.mp j.2))).key)
  have hLlen : L.length = r.count.val := by simp [L]
  have hLsub : L ⊆ qr.map Prod.fst := by
    intro x hx
    simp only [L, List.mem_map, List.mem_attach, true_and] at hx
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    have hjl := List.mem_range.mp hj
    obtain ⟨q0, hm, _⟩ := hact_qr j hjl (hvl j hjl) (hactive j hjl)
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.1 < r.count.val := by have := i.2; omega
    have hj : j.1 < r.count.val := by have := j.2; omega
    simp only [L, List.get_eq_getElem, List.getElem_map, List.getElem_attach, List.getElem_range] at hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hk := keyOf_inj
      ((hswfs i.1 hi).keyCanon (hused ss hss i.1 hi (hvl i.1 hi)))
      ((hswfs j.1 hj).keyCanon (hused ss hss j.1 hj (hvl j.1 hj))) hij
    exact huniq i.1 j.1 hi hj hne' (hactive i.1 hi) (hactive j.1 hj) hk
  have hsub : L.Subperm (qr.map Prod.fst) := List.subperm_of_subset hLnd hLsub
  have := hsub.length_le
  simp only [List.length_map] at this
  omega

/-- `reasm.Reassembly.open` under `ReasmInv`: when a slot is allocated (`idx < r.count`),
establishes `ReasmInv` with a fresh empty gathering entry for `(keyOf key, now)`. -/

theorem reasm_open_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr)
    (hto : timeout_ms.val = timeout cfg (keyOf key)) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → 0 < r.free_pages.val → ∀ ss,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧ 0 < r.free_pages.val ∧
        ReasmInv mem cfg r'
          (qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })])) := by
  obtain ⟨deadline, hdlEq⟩ : ∃ d, core.num.U64.saturating_add now timeout_ms = d := ⟨_, rfl⟩
  have hfresh_wf : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key := by
    intro ss hss j hj hjl hact heq
    obtain ⟨ss0, bs, hss0, hbs, _⟩ := hinv.wf.memSlices
    rw [hss, Result.ok.injEq] at hss0; subst hss0
    obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
    obtain ⟨q, hmem, _⟩ := hact_qr j hj hjl hact
    rw [heq] at hmem
    exact hfresh q hmem
  obtain ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hmem', _, _, _, hwf', hfull, hroom⟩ :=
    reasm_open_wf_spec mem r key now timeout_ms deadline hdlEq hinv.wf hcanon hfresh_wf
  refine ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hfull, ?_⟩
  intro hlt
  obtain ⟨hdm_pos, hfp_pos, hearl', hss_eq⟩ := hroom hlt
  obtain ⟨ss, bs, hss, hbs, hm0⟩ := hinv.wf.memSlices
  have hcnt : r.count.val ≤ ss.length := hm0.countLe
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hss'_val⟩ := hss_eq ss ss' hss hss'
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let newQ : FictionetSpec.Ip.Host.Reassembly :=
    { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
  let newSlot : reasm.Slot := openSlot key now timeout_ms deadline
  have hwas_inact : (ss.val[idx.val]'hidx_vl).phase.isActive = false := by
    rw [hidx_free]; rfl
  have htake_set : ss'.val.take r.count.val = (ss.val.take r.count.val).set idx.val newSlot := by
    rw [hss'_val, list_take_set]
  have hearl_eq' : r'.earliest.val = minWake (ss'.val.take r'.count.val) := by
    rw [hcnt', hearl', hearl, htake_set]
    have hlt_take : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have hinact_take : ((ss.val.take r.count.val)[idx.val]'hlt_take).phase.isActive = false := by
      rw [List.getElem_take]; exact hwas_inact
    symm
    exact minWake_set_from_inactive _ idx.val newSlot hlt_take hinact_take rfl
  have hnew_match : SlotMatches cfg r.data_max.val bs newSlot (keyOf key) newQ := by
    refine
      { keyEq := rfl
        keyCanon := hcanon
        phaseMatch := Or.inl ⟨rfl, rfl⟩
        deadlineEq := by
          simp only [newSlot, openSlot]
          rw [← hdlEq]
          rw [core.num.U64.saturating_add_val_eq, hto]; simp; rfl
        firstEq := rfl
        timeoutEq := hto
        lastWitness := fun _ _ h => (nomatch h)
        gathering := fun _ => ?_ }
    refine ⟨Or.inl ⟨free_total, rfl⟩, (by change reasm.FREE.reach.val = 0; exact free_reach),
      (fun _ h => (nomatch h)), ?_, ?_,
      (by change reasm.FREE.ecn.val = 0; exact free_ecn),
      (by change (reasm.FREE.ecn.val &&& 9) ≠ 9; rw [free_ecn]; decide),
      ⟨fun _ => rfl, fun _ => (by change reasm.FREE.head.val = 0; exact free_head)⟩, fun _ h => (nomatch h)⟩
    · intro b
      rw [openSlot_mark]
      simp only [newQ, List.not_mem_nil, false_and, exists_false, Bool.false_eq_true]
    · intro _ ⟨_, hf, _⟩; cases hf
  refine ⟨hdm_pos, hfp_pos,
    { wf := hwf'
      pairwise := pairwise_append_fresh hinv.pairwise (keyOf key) newQ hfresh
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }⟩
  rw [hss', Result.ok.injEq] at hss1; subst hss1
  rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
  refine ⟨hearl_eq', ?_, ?_⟩
  · intro i hi hilen hact
    have hget : ss'.val[i]'hilen = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hilen) := by
      generalize hL : ss'.val = L at hilen hss'_val ⊢; subst hss'_val; rfl
    rw [hget] at hact ⊢
    by_cases heq : i = idx.val
    · subst heq
      rw [List.getElem_set_self]
      exact ⟨newQ, List.mem_append_right _ List.mem_cons_self, by rw [hdm']; exact hnew_match⟩
    · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
      obtain ⟨q, hmem, hm⟩ := hact_qr i (by rw [← hcnt']; exact hi) (by show i < ss.length; have : i < ss'.length := hilen; omega) hact
      exact ⟨q, List.mem_append_left _ hmem, by rw [hdm']; exact hm⟩
  · intro k q hmem
    rcases List.mem_append.mp hmem with hmem_old | hmem_new
    · obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem_old
      have hine : i ≠ idx.val := by
        intro heq; subst heq
        rw [hwas_inact] at hact; cases hact
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, by rw [hcnt']; exact hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']; exact hm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem_new
      obtain ⟨rfl, rfl⟩ := hmem_new
      have hilen' : idx.val < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨idx.val, by rw [hcnt']; exact hlt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_self]; rfl
      · simp only [hss'_val, List.getElem_set_self, hdm']; exact hnew_match


end IpLayerReassemble
