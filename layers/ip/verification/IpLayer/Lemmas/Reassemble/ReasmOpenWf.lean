import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Runs

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_wake_spec`, `find_loop_spec`, `reasm_find_wf_spec`, `reasm_find_spec`, `first_free_loop_spec`, `reasm_first_free_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- `reasm.Reassembly.wake` returns `r.earliest`, with `qr = [] ↔ r.earliest.val = U64.max`
and every expired slot bounding `r.earliest.val ≤ now.val`. -/
theorem reasm_wake_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) :
    reasm.Reassembly.wake mem r = ok r.earliest ∧
    (qr = [] ↔ r.earliest.val = U64.max) ∧
    (∀ (i : Usize) (now : U64), i.val < r.count.val →
      reasm.Reassembly.expired mem r i now = ok true →
      r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, _⟩ := hinv.wf.memSlices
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

private theorem find_loop_spec (count : Usize) (key : reasm.Key) (slots : Slice reasm.Slot)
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

theorem reasm_find_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (key : reasm.Key)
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
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    find_loop_spec r.count key ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.find
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl hact
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl hact

theorem reasm_find_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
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
          SlotMatches cfg r.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q) ∧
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

private theorem first_free_loop_spec (count : Usize) (slots : Slice reasm.Slot)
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

theorem reasm_first_free_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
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
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    first_free_loop_spec r.count ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.first_free
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl

/-! ### `open` -/

theorem reasm_open_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (key : reasm.Key) (now timeout_ms deadline : U64)
    (hdlEq : core.num.U64.saturating_add now timeout_ms = deadline)
    (hwf : ReasmWf mem r) (hcanon : KeyCanonical key)
    (hfresh : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.memory = r.memory ∧
      ReasmWf mem r' ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧
        r'.earliest.val = min r.earliest.val (slotWake deadline) ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          (∃ h : idx.val < ss.val.length, (ss.val[idx.val]'h).phase = .Free) ∧
          ss'.length = ss.length ∧
          ss'.val = ss.val.set idx.val
            { phase := .Gathering, key := key, deadline := deadline, first := now,
              timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8 }) := by
  unfold reasm.Reassembly.open
  simp only [lift, bind_ok, hdlEq]
  by_cases hdm0 : r.data_max = 0#usize
  · refine ⟨r.count, r, by simp only [hdm0, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, hwf,
      fun _ => ⟨rfl, fun hpos => by exfalso; have : r.data_max.val = 0 := by rw [hdm0]; rfl
                                    omega⟩, fun h => by omega⟩
  · have hdm_pos : 0 < r.data_max.val := by
      have : r.data_max.val ≠ 0 := fun e => hdm0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
    obtain ⟨idx, hff, hidx_le, hfree, hall⟩ := reasm_first_free_spec mem r hwf ss hss
    simp only [hdm0, ↓reduceIte, hff, bind_ok]
    by_cases hfull : idx = r.count
    · refine ⟨r.count, r, by simp only [hfull, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, hwf,
        fun _ => ⟨rfl, fun _ ss' hss' j hj hjl => ?_⟩, fun h => by omega⟩
      rw [hss, Result.ok.injEq] at hss'; subst hss'
      exact hall hfull j hj hjl
    · have hidx_lt : idx.val < r.count.val := by
        have : idx.val ≠ r.count.val := fun e => hfull (UScalar.eq_of_val_eq e)
        omega
      have hidx_sl : idx.val < ss.length := by omega
      obtain ⟨hidx_vl, hidx_free⟩ := hfree hidx_lt
      obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
      obtain ⟨_, idxBack, hidxMut, _, hidxBack⟩ := slice_index_mut_ok ss idx hidx_sl
      let newSlot : reasm.Slot :=
        { phase := .Gathering, key := key, deadline := deadline, first := now,
          timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
          total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
          cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
          zero_quote := Array.repeat 8#usize 0#u8 }
      let ss' := ss.set idx newSlot
      have hss'_val : ss'.val = ss.val.set idx.val newSlot := Slice.set_val_eq ss idx newSlot
      have hss'_len : ss'.length = ss.length := by
        simp only [Slice.length, hss'_val, List.length_set]
      have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
        hrefS ss' hss'_len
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
      let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb :=
        { r with slots := backS ss', earliest := earliest' }
      have hopen_eq : (do
          let (s, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
          let (_, index_mut_back) ← Slice.index_mut_usize s idx
          let wake ← if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline
          if wake < r.earliest then
            ok (idx, { r with slots := as_mut_back (index_mut_back newSlot), earliest := wake })
          else
            ok (idx, { r with slots := as_mut_back (index_mut_back newSlot) })) = ok (idx, r') := by
        rw [hmutS, bind_ok]
        show (Std.bind (Slice.index_mut_usize ss idx) _) = _
        rw [hidxMut, bind_ok]
        show (Std.bind (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) _) = _
        rw [hw, bind_ok, hidxBack]
        dsimp only [ss', r', earliest']
        split_ifs <;> rfl
      have hwf' : ReasmWf mem r' := by
        refine
          { laws := hwf.laws
            dataMaxBound := hwf.dataMaxBound
            dataMaxAligned := hwf.dataMaxAligned
            holdingBound := hwf.holdingBound
            memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
        · intro i hi
          dsimp only [r'] at hi
          have hil' : i < ss'.val.length := by show i < ss'.length; omega
          rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hwas := hswfs idx.val hidx_lt
            have hfc := hwas.freeClean hidx_free
            exact
              { blocks01 := hwas.blocks01
                freeClean := fun h => nomatch h
                reachBound := Nat.zero_le _
                headBound := fun _ => Nat.zero_le _
                zeroBound := fun _ => le_refl _
                totalBound := fun _ => Or.inl rfl
                tailClean := fun _ b _ hb => hfc b hb
                keyCanon := fun _ => hcanon }
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hswfs i hi
        · intro i hi
          dsimp only [r'] at hi
          have hil' : i < ss'.val.length := by show i < ss'.length; omega
          rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hnh : ¬ (idx.val = r.holding.val) := by
              intro hh
              have := (hheld idx.val hidx_lt).mpr hh
              rw [hidx_free] at this; cases this
            exact ⟨(fun h => nomatch h), fun h => absurd h hnh⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hheld i hi
        · intro i j hi hj hne hacti hactj
          dsimp only [r'] at hi hj
          have hili : i < ss'.val.length := by show i < ss'.length; omega
          have hilj : j < ss'.val.length := by show j < ss'.length; omega
          have hget : ∀ k (hk : k < ss'.val.length),
              ss'.val[k]'hk = (ss.val.set idx.val newSlot)[k]'(by rw [← hss'_val]; exact hk) := by
            intro k hk; simp only [hss'_val]
          rw [hget i hili] at hacti ⊢
          rw [hget j hilj] at hactj ⊢
          by_cases hiidx : i = idx.val
          · subst hiidx
            have hjne : j ≠ idx.val := Ne.symm hne
            rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
            rw [List.getElem_set_self]
            exact Ne.symm (hfresh ss hss j hj (by show j < ss.length; omega) hactj)
          · by_cases hjidx : j = idx.val
            · subst hjidx
              rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
              rw [List.getElem_set_self]
              exact hfresh ss hss i hi (by show i < ss.length; omega) hacti
            · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
              rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
              exact huniq i j hi hj hne hacti hactj
      refine ⟨idx, r', ?_, hidx_le, rfl, rfl, rfl, rfl, hwf', fun h => absurd h hfull, ?_⟩
      · simp only [hfull, ↓reduceIte]
        exact hopen_eq
      · intro _
        refine ⟨hdm_pos, hearl_val, ?_⟩
        intro ss1 ss1' h1 h1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
        exact ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hss'_val⟩

/-- When every slot of the table is in use and none is held, the entries of the RFC table are at least as many
as the slots: the active slots have distinct keys, each the key of an entry. -/
theorem reasm_all_used_le {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) (hhold : r.holding = r.count)
    (hused : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free) :
    r.count.val ≤ qr.length := by
  obtain ⟨ss, bs, hss, hbs, hcnt, _, hswfs, hheld, huniq⟩ := hinv.wf.memSlices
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
theorem reasm_open_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr)
    (hto : timeout_ms.val = timeout cfg (keyOf key)) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧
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
  obtain ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hmem', hwf', hfull, hroom⟩ :=
    reasm_open_wf_spec mem r key now timeout_ms deadline hdlEq hinv.wf hcanon hfresh_wf
  refine ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hfull, ?_⟩
  intro hlt
  obtain ⟨hdm_pos, hearl', hss_eq⟩ := hroom hlt
  obtain ⟨ss, bs, hss, hbs, hcnt, _, hswfs, _, _⟩ := hinv.wf.memSlices
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hss'_val⟩ := hss_eq ss ss' hss hss'
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let newQ : FictionetSpec.Ip.Host.Reassembly :=
    { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
  let newSlot : reasm.Slot :=
    { phase := .Gathering, key := key, deadline := deadline, first := now,
      timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
      total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
      cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
      zero_quote := Array.repeat 8#usize 0#u8 }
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
  have hnew_match : SlotMatches cfg r.data_max.val bs idx.val newSlot (keyOf key) newQ := by
    have hclean_idx := (hswfs idx.val hlt).freeClean hidx_free
    refine
      { keyEq := rfl
        keyCanon := hcanon
        phaseMatch := Or.inl ⟨rfl, rfl⟩
        deadlineEq := by
          dsimp only [newSlot]; rw [← hdlEq, core.num.U64.saturating_add_val_eq, hto]; simp; rfl
        firstEq := rfl
        timeoutEq := hto
        lastWitness := fun _ _ h => nomatch h
        gathering := fun _ => ?_ }
    refine ⟨Or.inl ⟨rfl, rfl⟩, (by change (0#usize).val = 0; scalar_tac), (fun _ h => nomatch h), ?_, ?_,
      (by change (0#u8).val = 0; scalar_tac),
      (by change ((0#u8).val &&& 9) ≠ 9; rw [show (0#u8).val = 0 by scalar_tac]; decide),
      ⟨fun _ => rfl, fun _ => (by change (0#usize).val = 0; scalar_tac)⟩, fun _ h => nomatch h⟩
    · intro b hb
      rw [hclean_idx b hb]
      simp only [newQ, Option.some.injEq, List.not_mem_nil, false_and, exists_false, iff_false]
      exact u8_zero_ne_one
    · intro _ ⟨_, hf, _⟩; cases hf
  refine ⟨hdm_pos,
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

/-! ### `recount` -/

private theorem recount_loop_spec (count : Usize) (slots : Slice reasm.Slot)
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

theorem reasm_recount_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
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

end Engine

end IpLayerReassemble
