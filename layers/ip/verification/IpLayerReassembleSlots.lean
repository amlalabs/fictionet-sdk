import IpLayerReassembleInv

/-! # Reassembly: `slot`, `expired`, `wake`, `find`, `first_free` and `recount`

What reads the slots and changes no octet of the arena. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

theorem reasm_slot_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length),
        reasm.Reassembly.slot mem r idx = ok (ss.val[idx.val]'h) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hm0⟩ := hwf.memSlices
  have hcnt : r.count.val ≤ ss0.length := hm0.countLe
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hlt : idx.val < ss.length := by omega
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hlt
  refine ⟨by simpa [Slice.length] using hlt, ?_⟩
  unfold reasm.Reassembly.slot
  rw [hss, bind_ok, hsl, hslv]

theorem reasm_expired_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize) (now : U64)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        let sl := ss.val[idx.val]'h
        reasm.Reassembly.expired mem r idx now = ok b ∧
        (b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hm0⟩ := hwf.memSlices
  have hcnt : r.count.val ≤ ss0.length := hm0.countLe
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hlt : idx.val < ss.length := by omega
  have hlt' : idx.val < ss.val.length := by simpa [Slice.length] using hlt
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hlt
  refine ⟨hlt', (sl.phase.isActive && decide (sl.first.val + sl.timeout_ms.val ≤ now.val)), ?_, ?_⟩
  · unfold reasm.Reassembly.expired
    rw [hss, bind_ok, hsl, bind_ok]
    have hmain : ∀ used : Bool, (if (used && decide (sl.first ≤ now)) = true then do
          let i ← now - sl.first
          ok (decide (i ≥ sl.timeout_ms))
        else ok false) =
        ok (used && decide (sl.first.val + sl.timeout_ms.val ≤ now.val)) := by
      intro used
      cases used
      · simp
      · by_cases hle : sl.first ≤ now
        · have hle' : sl.first.val ≤ now.val := by scalar_tac
          obtain ⟨i, hi, hv⟩ := usize_sub_ok_u64 now sl.first hle'
          simp only [hle, decide_true, Bool.and_self, ↓reduceIte, hi, bind_ok, Bool.true_and]
          congr 1
          apply decide_eq_decide.mpr
          rw [ge_iff_le, UScalar.le_equiv, hv]; omega
        · have : ¬ sl.first.val + sl.timeout_ms.val ≤ now.val := by scalar_tac
          simp [hle, this]
    cases hp : sl.phase <;> simp only [reasm.Phase.isActive, bind_ok] <;>
      first | exact hmain true | exact hmain false
  · simp only [← hslv, Bool.and_eq_true, decide_eq_true_eq]

theorem reasm_expired_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (h : idx.val < ss.val.length) (b : Bool),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      let sl := ss.val[idx.val]'h
      reasm.Reassembly.expired mem r idx now = ok b ∧
      (b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val) ∧
      (b = true → ∃ q, (keyOf sl.key, q) ∈ qr ∧
        SlotMatches cfg r.data_max.val bs sl (keyOf sl.key) q ∧
        q.first + timeout cfg (keyOf sl.key) ≤ now.val ∧
        r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hss, hbs, hm0⟩ := hinv.wf.memSlices
  have hcnt : r.count.val ≤ ss.length := hm0.countLe
  obtain ⟨h, b, hexp, hbiff⟩ := reasm_expired_wf_spec mem r idx now hinv.wf hidx ss hss
  obtain ⟨hearl, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, h, b, hss, hbs, hexp, hbiff, ?_⟩
  intro hb
  obtain ⟨hact, hle⟩ := hbiff.mp hb
  obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hidx h hact
  have hdl := hm.deadlineEq
  have hto : q.first + timeout cfg (keyOf (ss.val[idx.val]'h).key) ≤ now.val := by
    rw [← hm.firstEq, ← hm.timeoutEq]; exact hle
  have hdl_le : (ss.val[idx.val]'h).deadline.val ≤ now.val := by
    rw [hdl]; omega
  have hmem_take : (ss.val[idx.val]'h) ∈ ss.val.take r.count.val := by
    have htl : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have heq : (ss.val.take r.count.val)[idx.val]'htl = ss.val[idx.val]'h := List.getElem_take
    rw [← heq]
    exact List.getElem_mem htl
  have hwake : slotWake (ss.val[idx.val]'h).deadline ≤ now.val := by
    unfold slotWake; split_ifs <;> omega
  have hearl_le : r.earliest.val ≤ now.val := by
    rw [hearl]
    exact Nat.le_trans (minWake_le_mem _ _ hmem_take hact) (by omega)
  exact ⟨q, hmem, hm, hto, hearl_le⟩

/-- `reasm.Reassembly.wake` returns `r.earliest`, with `qr = [] ↔ r.earliest.val = U64.max`
and every expired slot bounding `r.earliest.val ≤ now.val`. -/
theorem reasm_wake_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) :
    reasm.Reassembly.wake mem r = ok r.earliest ∧
    (qr = [] ↔ r.earliest.val = U64.max) ∧
    (∀ (i : Usize) (now : U64), i.val < r.count.val →
      reasm.Reassembly.expired mem r i now = ok true →
      r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hss, hbs, hm0⟩ := hinv.wf.memSlices
  have hcnt : r.count.val ≤ ss.length := hm0.countLe
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨rfl, ?_, ?_⟩
  · rw [hearl, minWake_eq_max_iff]
    constructor
    · intro hnil sl hsl
      rw [List.mem_iff_getElem] at hsl
      obtain ⟨i, hi, rfl⟩ := hsl
      have hilen : i < ss.val.length := by rw [List.length_take] at hi; omega
      have hicnt : i < r.count.val := by rw [List.length_take] at hi; omega
      rw [List.getElem_take]
      cases hact : (ss.val[i]'hilen).phase.isActive with
      | false => rfl
      | true =>
        obtain ⟨_, hmem, _⟩ := hact_qr i hicnt hilen hact
        rw [hnil] at hmem; cases hmem
    · intro hall
      cases hqr : qr with
      | nil => rfl
      | cons e rest =>
        have hmem : e ∈ qr := by rw [hqr]; exact List.mem_cons_self
        obtain ⟨i, hicnt, hilen, hact, _⟩ := hqr_act e.1 e.2 hmem
        have htl : i < (ss.val.take r.count.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hcnt; omega
        have hmem_take : ss.val[i]'hilen ∈ ss.val.take r.count.val := by
          have heq : (ss.val.take r.count.val)[i]'htl = ss.val[i]'hilen := List.getElem_take
          rw [← heq]; exact List.getElem_mem htl
        have hf := hall _ hmem_take
        rw [hact] at hf; cases hf
  · intro i now hi hexp
    obtain ⟨_, _, _, b, _, _, hexp', _, htrue⟩ := reasm_expired_spec mem cfg r qr i now hinv hi
    rw [hexp, Result.ok.injEq] at hexp'
    subst hexp'
    obtain ⟨_, _, _, _, hle⟩ := htrue rfl
    exact hle

/-! ### `find` and `first_free` -/

theorem find_loop_spec (count : Usize) (key : reasm.Key) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, reasm.Reassembly.find_loop count key slots k = ok idx ∧
        k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
        (∀ j, k.val ≤ j → j < idx.val →
          ∀ (hj : j < slots.val.length),
            (slots.val[j]'hj).phase.isActive = true → (slots.val[j]'hj).key ≠ key) ∧
        (idx.val < count.val →
          ∃ (h : idx.val < slots.val.length),
            (slots.val[idx.val]'h).phase.isActive = true ∧
            (slots.val[idx.val]'h).key = key) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    rw [reasm.Reassembly.find_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨count, by simp only [hnotlt, ↓reduceIte], hk_le, le_refl _, ?_, fun h => by omega⟩
    intro j hj1 hj2; omega
  | succ n ih =>
    intro k hk_le hk
    rw [reasm.Reassembly.find_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      obtain ⟨b, hb, hbiff⟩ := same_key_spec sl.key key
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hstep : (if k < count then do
            let slot ← Slice.index_usize slots k
            let used ← match slot.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let b0 ← reasm.same_key slot.key key
            if used && b0 then ok k else do
              let at2 ← k + 1#usize
              reasm.Reassembly.find_loop count key slots at2
          else ok count) =
          (if sl.phase.isActive && b then ok k else do
            let at2 ← k + 1#usize
            reasm.Reassembly.find_loop count key slots at2) := by
        simp only [hlt, ↓reduceIte, hsl, bind_ok]
        rw [hphase, bind_ok, hb, bind_ok]
      by_cases hhit : (sl.phase.isActive && b) = true
      · obtain ⟨hact, hbe⟩ := Bool.and_eq_true _ _ |>.mp hhit
        refine ⟨k, ?_, le_refl _, by omega, fun j h1 h2 => by omega, fun _ => ?_⟩
        · refine hstep.trans ?_; simp only [hhit, ↓reduceIte]
        · exact ⟨hksl', by rw [← hslv]; exact hact, by rw [← hslv]; exact hbiff.mp hbe⟩
      · have hhit_f : (sl.phase.isActive && b) = false := Bool.eq_false_iff.mpr hhit
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, ?_, by omega, h2, ?_, hfound⟩
        · refine hstep.trans ?_; simp only [hhit_f, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hidx]
        · intro j hj1 hj2 hjl hact heqk
          by_cases hjk : j = k.val
          · subst hjk
            apply hhit
            rw [Bool.and_eq_true]
            exact ⟨by rw [hslv]; exact hact, hbiff.mpr (by rw [hslv]; exact heqk)⟩
          · exact hprev j (by rw [hk1v]; omega) hj2 hjl hact heqk
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨count, by simp only [hlt, ↓reduceIte], hk_le, le_refl _, fun j h1 h2 => by omega,
        fun h => by omega⟩

theorem reasm_find_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (key : reasm.Key)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, reasm.Reassembly.find mem r key = ok idx ∧
        idx.val ≤ r.count.val ∧
        (idx.val < r.count.val →
          ∃ (h : idx.val < ss.val.length),
            (ss.val[idx.val]'h).phase.isActive = true ∧
            (ss.val[idx.val]'h).key = key) ∧
        (idx = r.count →
          ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
            (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hm0⟩ := hwf.memSlices
  have hcnt : r.count.val ≤ ss0.length := hm0.countLe
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    find_loop_spec r.count key ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.find
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl hact
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl hact

theorem reasm_find_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      reasm.Reassembly.find mem r key = ok idx ∧
      idx.val ≤ r.count.val ∧
      (idx.val < r.count.val →
        ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
          (ss.val[idx.val]'h).phase.isActive = true ∧
          (ss.val[idx.val]'h).key = key ∧
          (keyOf key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs (ss.val[idx.val]'h) (keyOf key) q) ∧
      (idx = r.count → ∀ q, (keyOf key, q) ∉ qr) := by
  obtain ⟨ss, bs, hss, hbs, _⟩ := hinv.wf.memSlices
  obtain ⟨idx, hfind, hle, hfound, hmiss⟩ := reasm_find_wf_spec mem r key hinv.wf ss hss
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, idx, hss, hbs, hfind, hle, ?_, ?_⟩
  · intro hlt
    obtain ⟨h, hact, hkeq⟩ := hfound hlt
    obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hlt h hact
    rw [hkeq] at hmem hm
    exact ⟨h, q, hact, hkeq, hmem, hm⟩
  · intro heq q hmem
    obtain ⟨j, hjcnt, hjlen, hact, hm⟩ := hqr_act (keyOf key) q hmem
    have hkeq : (ss.val[j]'hjlen).key = key :=
      keyOf_inj hm.keyCanon hcanon hm.keyEq.symm
    exact hmiss heq j hjcnt hjlen hact hkeq

theorem first_free_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, reasm.Reassembly.first_free_loop count slots k = ok idx ∧
        k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
        (∀ j, k.val ≤ j → j < idx.val →
          ∀ (hj : j < slots.val.length), (slots.val[j]'hj).phase ≠ .Free) ∧
        (idx.val < count.val →
          ∃ (h : idx.val < slots.val.length), (slots.val[idx.val]'h).phase = .Free) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    rw [reasm.Reassembly.first_free_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨count, by simp only [hnotlt, ↓reduceIte], hk_le, le_refl _,
      fun j h1 h2 => by omega, fun h => by omega⟩
  | succ n ih =>
    intro k hk_le hk
    rw [reasm.Reassembly.first_free_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      simp only [hlt, ↓reduceIte, hsl, bind_ok]
      cases hph : sl.phase with
      | Free =>
        refine ⟨k, by simp only [bind_ok, ↓reduceIte], le_refl _, by omega,
          fun j h1 h2 => by omega, fun _ => ⟨hksl', by rw [← hslv, hph]⟩⟩
      | Gathering =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
      | Abandoned =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
      | Held =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨count, by simp only [hlt, ↓reduceIte], hk_le, le_refl _,
        fun j h1 h2 => by omega, fun h => by omega⟩

theorem reasm_first_free_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, reasm.Reassembly.first_free mem r = ok idx ∧
        idx.val ≤ r.count.val ∧
        (idx.val < r.count.val →
          ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Free) ∧
        (idx = r.count →
          ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
            (ss.val[j]'hj).phase ≠ .Free) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hm0⟩ := hwf.memSlices
  have hcnt : r.count.val ≤ ss0.length := hm0.countLe
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    first_free_loop_spec r.count ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.first_free
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl

/-! ### `recount` -/

theorem recount_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize) (acc : U64), count.val - k.val ≤ n →
      ∃ e : U64, reasm.Reassembly.recount_loop count slots acc k = ok e ∧
        e.val = minWake ((slots.val.take count.val).drop k.val) acc.val := by
  intro n
  induction n with
  | zero =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    have hnil : (slots.val.take count.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    refine ⟨acc, by simp only [hnotlt, ↓reduceIte], by rw [hnil]; rfl⟩
  | succ n ih =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hkl : k.val < (slots.val.take count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; omega
      have hdrop : (slots.val.take count.val).drop k.val =
          slots.val[k.val]'(by simpa [Slice.length] using hksl) ::
            (slots.val.take count.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hwake_ex : ∃ w : U64,
          (if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline) = ok w ∧
          w.val = slotWake sl.deadline := by
        by_cases hdm : sl.deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨sl.deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : sl.deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let acc1 : U64 := if sl.phase.isActive && (w < acc) then w else acc
      have hacc1_eq : (if sl.phase.isActive && (w < acc) then ok w else ok acc) = ok acc1 := by
        dsimp only [acc1]; split_ifs <;> rfl
      have hacc1_val : acc1.val =
          if sl.phase.isActive && slotWake sl.deadline < acc.val then slotWake sl.deadline else acc.val := by
        dsimp only [acc1]
        cases hact : sl.phase.isActive
        · simp
        · simp only [Bool.true_and, decide_eq_true_eq]
          by_cases hltw : w < acc
          · have hltw' : slotWake sl.deadline < acc.val := by rw [← hwv]; scalar_tac
            simp only [hltw, hltw', ↓reduceIte, hwv]
          · have hgew' : ¬ (slotWake sl.deadline < acc.val) := by rw [← hwv]; scalar_tac
            simp only [hltw, hgew', ↓reduceIte]
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
      obtain ⟨e, he, hev⟩ := ih k1 acc1 (by rw [hk1v]; omega)
      refine ⟨e, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hsl, bind_ok]
        have hstep_b : (do
            let used ← match sl.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let wake ← if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline
            let acc' ← if used && (wake < acc) then ok wake else ok acc
            let k' ← k + 1#usize
            reasm.Reassembly.recount_loop count slots acc' k') = ok e := by
          rw [hphase, bind_ok, hw, bind_ok, hacc1_eq, bind_ok, hk1, bind_ok, he]
        exact hstep_b
      · rw [hev, hk1v, hdrop]
        unfold minWake
        simp only [List.foldl_cons, ← hslv, hacc1_val]
    · have hge : count.val ≤ k.val := by scalar_tac
      have hnil : (slots.val.take count.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
      refine ⟨acc, by simp only [hlt, ↓reduceIte], by rw [hnil]; rfl⟩

theorem reasm_recount_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt : r.count.val ≤ ss.length) :
    ∃ e : U64,
      reasm.Reassembly.recount mem r = ok { r with earliest := e } ∧
      e.val = minWake (ss.val.take r.count.val) := by
  obtain ⟨e, he, hev⟩ := recount_loop_spec r.count ss hcnt r.count.val 0#usize core.num.U64.MAX
    (Nat.sub_le _ _)
  refine ⟨e, ?_, ?_⟩
  · unfold reasm.Reassembly.recount
    rw [hss, bind_ok, he, bind_ok]
  · rw [hev, u64_max_val]
    rw [show (0#usize).val = 0 by scalar_tac, List.drop_zero]

end IpLayerReassemble
