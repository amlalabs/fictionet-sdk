import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Inv.Reasm.Builders
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Arrive.SlotsMove
import CoreProofs.Lemmas.Loop.Admissible

/-! # Reassembly arrival-order turn helpers (`put_last`, `oldest`)

This file: `put_last_spec`, `minWake_congr`, `reasm_oldest_spec`, and `IpLayerMoves.put_last_slots`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire

/-! ### `put_last` -/

private theorem put_last_in_loop_spec (count turn : Usize) :
    ∀ (n : Nat) (slots : Slice reasm.Slot) (other : Usize),
      count.val ≤ slots.length → count.val - other.val ≤ n →
      ∃ slots' : Slice reasm.Slot,
        reasm.put_last_in_loop slots count turn other = ok slots' ∧
        slots'.length = slots.length ∧
        (∀ j (hj : j < slots'.val.length) (hj0 : j < slots.val.length),
          slots'.val[j]'hj =
            { slots.val[j]'hj0 with turn := (slots'.val[j]'hj).turn }) ∧
        (∀ j (hj : j < slots'.val.length) (hj0 : j < slots.val.length),
          (slots'.val[j]'hj).turn.val =
            if other.val ≤ j ∧ j < count.val ∧ turn.val < (slots.val[j]'hj0).turn.val
            then (slots.val[j]'hj0).turn.val - 1
            else (slots.val[j]'hj0).turn.val) := by
  intro n
  induction n with
  | zero =>
    intro slots other hle hsub
    rw [reasm.put_last_in_loop]
    have hnotlt : ¬ (other < count) := by show ¬ (other.val < count.val); omega
    refine ⟨slots, by simp only [hnotlt, ↓reduceIte], rfl, fun j hj hj0 => rfl, fun j hj hj0 => ?_⟩
    have hcond : ¬ (other.val ≤ j ∧ j < count.val ∧ turn.val < (slots.val[j]'hj0).turn.val) := by omega
    simp only [hcond, ↓reduceIte]
  | succ n ih =>
    intro slots other hle hsub
    rw [reasm.put_last_in_loop]
    by_cases hlt : other < count
    · have hot_lt : other.val < count.val := by scalar_tac
      have hot_sl : other.val < slots.length := by omega
      have hot_vl : other.val < slots.val.length := by simpa [Slice.length] using hot_sl
      obtain ⟨sl, idxBack, hidx_post⟩ := slice_index_mut_ok slots other hot_sl
      have hidxMut := hidx_post.ok_eq
      have hslv := hidx_post.x_eq
      have hidxBack := hidx_post.back_eq
      have hdec : ∃ newTurn : Usize,
          (if sl.turn > turn then sl.turn - 1#usize else ok sl.turn) = ok newTurn ∧
          newTurn.val = if turn.val < sl.turn.val then sl.turn.val - 1 else sl.turn.val := by
        by_cases hgt : sl.turn > turn
        · have hgtv : turn.val < sl.turn.val := by scalar_tac
          obtain ⟨t1, ht1, ht1v, _⟩ := ok_of_spec (UScalar.sub_spec (x := sl.turn) (y := 1#usize) (by scalar_tac))
          refine ⟨t1, by simp only [hgt, ↓reduceIte, ht1], ?_⟩
          simp only [hgtv, ↓reduceIte]; exact ht1v
        · have hlev : ¬ (turn.val < sl.turn.val) := by intro h; apply hgt; show turn.val < sl.turn.val; exact h
          exact ⟨sl.turn, by simp only [hgt, ↓reduceIte], by simp only [hlev, ↓reduceIte]⟩
      obtain ⟨newTurn, hnt_ok, hnt_val⟩ := hdec
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨other1, hot1, hot1v⟩ := usize_add1_ok other (by omega)
      let sl1 : reasm.Slot := { sl with turn := newTurn }
      let slots1 : Slice reasm.Slot := slots.set other sl1
      have hs1_val : slots1.val = slots.val.set other.val sl1 := Slice.set_val_eq slots other sl1
      have hs1_len : slots1.length = slots.length := by
        simp only [Slice.length, hs1_val, List.length_set]
      obtain ⟨slots', hloop, hlen', hfields', hturns'⟩ :=
        ih slots1 other1 (by rw [hs1_len]; exact hle) (by rw [hot1v]; omega)
      refine ⟨slots', ?_, hlen'.trans hs1_len, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte]
        show (Std.bind (Slice.index_mut_usize slots other) _) = _
        rw [hidxMut, bind_ok]
        show (Std.bind (if sl.turn > turn then sl.turn - 1#usize else ok sl.turn) _) = _
        rw [hnt_ok, bind_ok]
        show (Std.bind (other + 1#usize) _) = _
        rw [hot1, bind_ok, hidxBack]
        exact hloop
      · intro j hj hj0
        have hj1 : j < slots1.val.length := by simp only [Slice.length] at *; omega
        have hstep := hfields' j hj hj1
        have hget1 : slots1.val[j]'hj1 =
            (slots.val.set other.val sl1)[j]'(by rw [← hs1_val]; exact hj1) := by
          simp only [hs1_val]
        rw [hstep, hget1]
        by_cases heq : j = other.val
        · subst heq; rw [List.getElem_set_self]; simp only [sl1, hslv]
        · rw [List.getElem_set_ne (Ne.symm heq)]
      · intro j hj hj0
        have hj1 : j < slots1.val.length := by simp only [Slice.length] at *; omega
        have hget1 : slots1.val[j]'hj1 =
            (slots.val.set other.val sl1)[j]'(by rw [← hs1_val]; exact hj1) := by
          simp only [hs1_val]
        have ht := hturns' j hj hj1
        rw [ht, hget1]
        by_cases heq : j = other.val
        · subst heq
          rw [List.getElem_set_self]
          have hno : ¬ (other1.val ≤ other.val ∧ other.val < count.val ∧ turn.val < sl1.turn.val) := by
            rw [hot1v]; omega
          have hlhs : (if other1.val ≤ other.val ∧ other.val < count.val ∧ turn.val < sl1.turn.val
              then sl1.turn.val - 1 else sl1.turn.val) = sl1.turn.val := by
            split_ifs; rfl
          rw [hlhs]
          simp only [le_refl, hot_lt, true_and]
          dsimp only [sl1]
          rw [hnt_val, hslv]
        · rw [List.getElem_set_ne (Ne.symm heq)]
          have hiff : (other1.val ≤ j ∧ j < count.val ∧ turn.val < (slots.val[j]'hj0).turn.val) ↔
              (other.val ≤ j ∧ j < count.val ∧ turn.val < (slots.val[j]'hj0).turn.val) := by
            rw [hot1v]; constructor <;> intro h <;> omega
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · rfl
    · have hge : count.val ≤ other.val := by scalar_tac
      refine ⟨slots, by simp only [hlt, ↓reduceIte], rfl, fun j hj hj0 => rfl, fun j hj hj0 => ?_⟩
      have hcond : ¬ (other.val ≤ j ∧ j < count.val ∧ turn.val < (slots.val[j]'hj0).turn.val) := by omega
      simp only [hcond, ↓reduceIte]

private theorem put_last_in_spec (slots : Slice reasm.Slot) (count atIdx turn : Usize)
    (hat : atIdx.val < count.val) (hle : count.val ≤ slots.length) :
    ∃ slots' : Slice reasm.Slot,
      reasm.put_last_in slots count atIdx turn = ok slots' ∧
      slots'.length = slots.length ∧
      (∀ j (hj : j < slots'.val.length) (hj0 : j < slots.val.length),
        slots'.val[j]'hj =
          { slots.val[j]'hj0 with turn := (slots'.val[j]'hj).turn }) ∧
      (∀ (h : atIdx.val < slots'.val.length), (slots'.val[atIdx.val]'h).turn.val = count.val - 1) ∧
      (∀ j, j < count.val → ∀ (hjl : j < slots'.val.length) (hj0 : j < slots.val.length), j ≠ atIdx.val →
        (slots'.val[j]'hjl).turn.val =
          if turn.val < (slots.val[j]'hj0).turn.val
          then (slots.val[j]'hj0).turn.val - 1
          else (slots.val[j]'hj0).turn.val) := by
  obtain ⟨slots1, hloop, hlen1, hfields1, hturns1⟩ :=
    put_last_in_loop_spec count turn count.val slots 0#usize hle (Nat.sub_le _ _)
  obtain ⟨lastTurn, hlt_ok, hlt_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := count) (y := 1#usize) (by change 1 ≤ count.val; omega))
  have hat_sl1 : atIdx.val < slots1.length := by omega
  obtain ⟨sl, idxBack, hidx_post⟩ := slice_index_mut_ok slots1 atIdx hat_sl1
  have hidxMut := hidx_post.ok_eq
  have hslv := hidx_post.x_eq
  have hidxBack := hidx_post.back_eq
  let sl' : reasm.Slot := { sl with turn := lastTurn }
  let slots' : Slice reasm.Slot := slots1.set atIdx sl'
  have hs'_val : slots'.val = slots1.val.set atIdx.val sl' := Slice.set_val_eq slots1 atIdx sl'
  have hs'_len : slots'.length = slots.length := by
    simp only [Slice.length, hs'_val, List.length_set]; exact hlen1
  refine ⟨slots', ?_, hs'_len, ?_, ?_, ?_⟩
  · unfold reasm.put_last_in
    rw [hloop, bind_ok]
    show (Std.bind (count - 1#usize) _) = _
    rw [hlt_ok, bind_ok]
    show (Std.bind (Slice.index_mut_usize slots1 atIdx) _) = _
    rw [hidxMut, bind_ok]
    show ok (idxBack sl') = ok slots'
    rw [hidxBack]
  · intro j hj hj0
    have hj1 : j < slots1.val.length := by simp only [Slice.length] at *; omega
    have hget : slots'.val[j]'hj = (slots1.val.set atIdx.val sl')[j]'(by rw [← hs'_val]; exact hj) := by
      simp only [hs'_val]
    rw [hget]
    by_cases heq : j = atIdx.val
    · subst heq
      rw [List.getElem_set_self]
      have hf := hfields1 atIdx.val hj1 hj0
      dsimp only [sl']
      rw [hslv, hf]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      exact hfields1 j hj1 hj0
  · intro h
    have hget : slots'.val[atIdx.val]'h = (slots1.val.set atIdx.val sl')[atIdx.val]'(by rw [← hs'_val]; exact h) := by
      simp only [hs'_val]
    rw [hget, List.getElem_set_self]
    exact hlt_val
  · intro j hj hjl hj0 hne
    have hj1 : j < slots1.val.length := by simp only [Slice.length] at *; omega
    have hget : slots'.val[j]'hjl = (slots1.val.set atIdx.val sl')[j]'(by rw [← hs'_val]; exact hjl) := by
      simp only [hs'_val]
    rw [hget, List.getElem_set_ne (Ne.symm hne)]
    have ht := hturns1 j hj1 hj0
    simp only [show (0#usize).val = 0 by scalar_tac, Nat.zero_le, hj, true_and] at ht
    exact ht

theorem put_last_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (ss : Slice reasm.Slot) (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss) :
    ∃ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss1 : Slice reasm.Slot),
      reasm.Reassembly.put_last mem r idx = ok r1 ∧
      r1.count = r.count ∧ r1.data_max = r.data_max ∧ r1.holding = r.holding ∧
      r1.earliest = r.earliest ∧ r1.memory = r.memory ∧
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 ∧
      ss1.length = ss.length ∧
      TurnsValid r.count.val ss1 ∧
      (∀ j (hj : j < ss1.val.length) (hj0 : j < ss.val.length),
        ss1.val[j]'hj = { ss.val[j]'hj0 with turn := (ss1.val[j]'hj).turn }) ∧
      (∀ (h : idx.val < ss1.val.length), (ss1.val[idx.val]'h).turn.val = r.count.val - 1) ∧
      (∀ j, j < r.count.val → ∀ (hjl : j < ss1.val.length), j ≠ idx.val →
        (ss1.val[j]'hjl).turn.val < r.count.val - 1) ∧
      (∀ i j, i < r.count.val → j < r.count.val →
        ∀ (hli : i < ss.val.length) (hlj : j < ss.val.length)
        (hli1 : i < ss1.val.length) (hlj1 : j < ss1.val.length),
        i ≠ idx.val → j ≠ idx.val →
        (ss.val[i]'hli).turn.val < (ss.val[j]'hlj).turn.val →
        (ss1.val[i]'hli1).turn.val < (ss1.val[j]'hlj1).turn.val) := by
  obtain ⟨ss0, bs, hsl⟩ := hwf.memSlices
  have hss0 := hsl.slots_ref
  have hcnt := hsl.count_le
  have htv := hsl.turns_valid
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl_ok, hsl_eq⟩ := slice_index_ok ss idx hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨ss1, hpl, hlen1, hfields1, hat1, hother1⟩ := put_last_in_spec ss r.count idx sl.turn hidx hcnt
  have hss1_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss1) = ok ss1 :=
    hrefS ss1 hlen1
  have hlt_other : ∀ j (hj : j < r.count.val) (hjl : j < ss1.val.length), j ≠ idx.val →
      (ss1.val[j]'hjl).turn.val < r.count.val - 1 := by
    intro j hj hjl hne
    have hj0 : j < ss.val.length := by simp only [Slice.length] at *; omega
    have h1 := hother1 j hj hjl hj0 hne
    have hjb := htv.1 j hj hj0
    have hib := htv.1 idx.val hidx hidx_vl
    have hne_t : (ss.val[j]'hj0).turn ≠ (ss.val[idx.val]'hidx_vl).turn :=
      htv.2 j idx.val hj hidx hj0 hidx_vl hne
    have hne_tv : (ss.val[j]'hj0).turn.val ≠ (ss.val[idx.val]'hidx_vl).turn.val :=
      fun heq => hne_t (UScalar.eq_of_val_eq heq)
    rw [h1, hsl_eq]
    split_ifs <;> omega
  have hmono : ∀ i j (hi : i < r.count.val) (hj : j < r.count.val)
      (hli : i < ss.val.length) (hlj : j < ss.val.length)
      (hli1 : i < ss1.val.length) (hlj1 : j < ss1.val.length),
      i ≠ idx.val → j ≠ idx.val →
      (ss.val[i]'hli).turn.val < (ss.val[j]'hlj).turn.val →
      (ss1.val[i]'hli1).turn.val < (ss1.val[j]'hlj1).turn.val := by
    intro i j hi hj hli hlj hli1 hlj1 hine hjne hlt
    have hi1 := hother1 i hi hli1 hli hine
    have hj1 := hother1 j hj hlj1 hlj hjne
    have hne_i : (ss.val[i]'hli).turn.val ≠ (ss.val[idx.val]'hidx_vl).turn.val :=
      fun heq => htv.2 i idx.val hi hidx hli hidx_vl hine (UScalar.eq_of_val_eq heq)
    have hne_j : (ss.val[j]'hlj).turn.val ≠ (ss.val[idx.val]'hidx_vl).turn.val :=
      fun heq => htv.2 j idx.val hj hidx hlj hidx_vl hjne (UScalar.eq_of_val_eq heq)
    rw [hi1, hj1, hsl_eq]
    split_ifs <;> omega
  have htv1 : TurnsValid r.count.val ss1 := by
    refine ⟨fun i hi hli1 => ?_, fun i j hi hj hli1 hlj1 hne => ?_⟩
    · by_cases heq : i = idx.val
      · subst heq; rw [hat1 hli1]; omega
      · have := hlt_other i hi hli1 heq; omega
    · intro heq
      have heqv : (ss1.val[i]'hli1).turn.val = (ss1.val[j]'hlj1).turn.val := congrArg UScalar.val heq
      by_cases hii : i = idx.val
      · subst hii
        have := hlt_other j hj hlj1 (Ne.symm hne)
        have ha := hat1 hli1
        omega
      · by_cases hji : j = idx.val
        · subst hji
          have := hlt_other i hi hli1 hii
          have ha := hat1 hlj1
          omega
        · have hli : i < ss.val.length := by simp only [Slice.length] at *; omega
          have hlj : j < ss.val.length := by simp only [Slice.length] at *; omega
          have hnet : (ss.val[i]'hli).turn.val ≠ (ss.val[j]'hlj).turn.val :=
            fun h => htv.2 i j hi hj hli hlj hne (UScalar.eq_of_val_eq h)
          rcases Nat.lt_or_gt_of_ne hnet with hlt | hgt
          · exact absurd heqv (Nat.ne_of_lt (hmono i j hi hj hli hlj hli1 hlj1 hii hji hlt))
          · exact absurd heqv.symm (Nat.ne_of_lt (hmono j i hj hi hlj hli hlj1 hli1 hji hii hgt))
  refine ⟨{ r with slots := backS ss1 }, ss1, ?_, rfl, rfl, rfl, rfl, rfl, hss1_ref, hlen1, htv1,
    hfields1, hat1, hlt_other, hmono⟩
  unfold reasm.Reassembly.put_last
  rw [hss, bind_ok, hsl_ok, bind_ok, hmutS, bind_ok]
  change (Std.bind (reasm.put_last_in ss r.count idx sl.turn) fun s3 => ok { r with slots := backS s3 }) = _
  rw [hpl, bind_ok]

theorem minWake_congr : ∀ (l1 l2 : List reasm.Slot) (acc : Nat),
    l1.length = l2.length →
    (∀ i (h1 : i < l1.length) (h2 : i < l2.length), slotWakeOpt (l1[i]'h1) = slotWakeOpt (l2[i]'h2)) →
    minWake l1 acc = minWake l2 acc := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 acc hlen _
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    intro l2 acc hlen hsame
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      have h0 : slotWakeOpt a = slotWakeOpt b := hsame 0 (by simp) (by simp)
      unfold minWake
      simp only [List.foldl_cons]
      have hacc : (if a.phase.isActive && slotWake a.deadline < acc then slotWake a.deadline else acc) =
          (if b.phase.isActive && slotWake b.deadline < acc then slotWake b.deadline else acc) := by
        unfold slotWakeOpt at h0
        cases ha : a.phase.isActive <;> cases hb : b.phase.isActive <;> simp [ha, hb] at h0 ⊢
        · exfalso
          have hlt : slotWake b.deadline < U64.max := by unfold slotWake; split_ifs <;> scalar_tac
          omega
        · exfalso
          have hlt : slotWake a.deadline < U64.max := by unfold slotWake; split_ifs <;> scalar_tac
          omega
        · rw [h0]
      rw [hacc]
      exact ih t2 _ (by simp at hlen; exact hlen) fun i h1 h2 =>
        hsame (i + 1) (by simp; omega) (by simp; omega)

/-! ### `oldest` -/

private theorem oldest_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length)
    (htv : TurnsValid count.val slots) :
    ∀ (n : Nat) (best bestTurn idx : Usize),
      count.val - idx.val ≤ n →
      idx.val ≤ count.val →
      (∀ j, j < idx.val → ∀ (hjl : j < slots.val.length),
        (slots.val[j]'hjl).phase.isActive = true → bestTurn.val ≤ (slots.val[j]'hjl).turn.val) →
      ((best = count ∧ bestTurn = count ∧
        ∀ j, j < idx.val → ∀ (hjl : j < slots.val.length), (slots.val[j]'hjl).phase.isActive = false) ∨
       (best.val < idx.val ∧ ∃ hbl : best.val < slots.val.length,
        (slots.val[best.val]'hbl).phase.isActive = true ∧ (slots.val[best.val]'hbl).turn = bestTurn)) →
      ∃ out : Usize,
        reasm.Reassembly.oldest_loop count slots best bestTurn idx = ok out ∧
        out.val ≤ count.val ∧
        (out = count → ∀ j, j < count.val → ∀ (hjl : j < slots.val.length),
          (slots.val[j]'hjl).phase.isActive = false) ∧
        (out.val < count.val → ∃ hol : out.val < slots.val.length,
          (slots.val[out.val]'hol).phase.isActive = true ∧
          ∀ j, j < count.val → ∀ (hjl : j < slots.val.length),
            (slots.val[j]'hjl).phase.isActive = true →
            (slots.val[out.val]'hol).turn.val ≤ (slots.val[j]'hjl).turn.val) := by
  intro n
  induction n with
  | zero =>
    intro best bestTurn idx hsub hle_i hmin hinv
    rw [reasm.Reassembly.oldest_loop]
    have hnotlt : ¬ (idx < count) := by show ¬ (idx.val < count.val); omega
    have hidx_eq : idx.val = count.val := by omega
    refine ⟨best, by simp only [hnotlt, ↓reduceIte], ?_, ?_, ?_⟩
    · rcases hinv with ⟨rfl, _, _⟩ | ⟨hlt, _⟩
      · exact le_refl _
      · omega
    · intro hbc j hj hjl
      rcases hinv with ⟨_, _, hall⟩ | ⟨hlt, _⟩
      · exact hall j (by omega) hjl
      · rw [hbc] at hlt; omega
    · intro hlt
      rcases hinv with ⟨rfl, _, _⟩ | ⟨_, hbl, hact, hteq⟩
      · omega
      · exact ⟨hbl, hact, fun j hj hjl haj => by rw [hteq]; exact hmin j (by omega) hjl haj⟩
  | succ n ih =>
    intro best bestTurn idx hsub hle_i hmin hinv
    rw [reasm.Reassembly.oldest_loop]
    by_cases hlt : idx < count
    · have hik : idx.val < count.val := by scalar_tac
      have hisl : idx.val < slots.length := by omega
      have hivl : idx.val < slots.val.length := by simpa [Slice.length] using hisl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots idx hisl
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨idx1, hidx1, hidx1v⟩ := usize_add1_ok idx (by omega)
      let take : Bool := sl.phase.isActive && decide (sl.turn < bestTurn)
      let best1 : Usize := if take = true then idx else best
      let turn1 : Usize := if take = true then sl.turn else bestTurn
      have hstep_ok : (if sl.phase.isActive && decide (sl.turn < bestTurn) then ok (idx, sl.turn) else ok (best, bestTurn)) =
          ok (best1, turn1) := by dsimp only [take, best1, turn1]; split_ifs <;> rfl
      have hmin1 : ∀ j (hj : j < idx1.val) (hjl : j < slots.val.length),
          (slots.val[j]'hjl).phase.isActive = true → turn1.val ≤ (slots.val[j]'hjl).turn.val := by
        intro j hj hjl haj
        by_cases hjeq : j = idx.val
        · subst hjeq
          have hact_sl : sl.phase.isActive = true := by rw [hslv]; exact haj
          by_cases ht : sl.turn < bestTurn
          · have htake : take = true := by simp only [take, hact_sl, ht, decide_true, Bool.and_self]
            have ht1 : turn1 = sl.turn := by simp only [turn1, htake, ↓reduceIte]
            rw [ht1, hslv]
          · have htake : take = false := by simp only [take, hact_sl, ht, decide_false, Bool.and_false]
            have ht1 : turn1 = bestTurn := by simp only [turn1, htake, Bool.false_eq_true, ↓reduceIte]
            have hge : bestTurn.val ≤ sl.turn.val := by
              have : ¬ (sl.turn.val < bestTurn.val) := ht; omega
            rw [ht1, ← hslv]; exact hge
        · have hjlt : j < idx.val := by rw [hidx1v] at hj; omega
          have hprev := hmin j hjlt hjl haj
          by_cases ht : take = true
          · have ht1 : turn1 = sl.turn := by simp only [turn1, ht, ↓reduceIte]
            have hltv : sl.turn.val < bestTurn.val :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp ht).2
            rw [ht1]; omega
          · have ht1 : turn1 = bestTurn := by dsimp only [turn1]; split_ifs; rfl
            rw [ht1]; exact hprev
      have hinv1 : ((best1 = count ∧ turn1 = count ∧
          ∀ j (hj : j < idx1.val) (hjl : j < slots.val.length), (slots.val[j]'hjl).phase.isActive = false) ∨
          (best1.val < idx1.val ∧ ∃ hbl : best1.val < slots.val.length,
            (slots.val[best1.val]'hbl).phase.isActive = true ∧ (slots.val[best1.val]'hbl).turn = turn1)) := by
        by_cases ht : take = true
        · right
          have hact_sl : sl.phase.isActive = true := ((Bool.and_eq_true _ _).mp ht).1
          have hb1 : best1 = idx := by dsimp only [best1]; split_ifs; rfl
          have ht1 : turn1 = sl.turn := by dsimp only [turn1]; split_ifs; rfl
          rw [hb1, ht1]
          exact ⟨by rw [hidx1v]; omega, hivl, by rw [← hslv]; exact hact_sl, congrArg reasm.Slot.turn hslv.symm⟩
        · have hb1 : best1 = best := by dsimp only [best1]; split_ifs; rfl
          have ht1 : turn1 = bestTurn := by dsimp only [turn1]; split_ifs; rfl
          rw [hb1, ht1]
          rcases hinv with ⟨hb_eq, ht_eq, hall⟩ | ⟨hblt, hbl, hact, hteq⟩
          · left
            have hinact_sl : sl.phase.isActive = false := by
              cases ha : sl.phase.isActive
              · rfl
              · exfalso; apply ht
                have htb : sl.turn.val < count.val := by rw [hslv]; exact htv.1 idx.val hik hivl
                have hlt_cnt : sl.turn < bestTurn := by rw [ht_eq]; exact htb
                simp only [take, ha, hlt_cnt, decide_true, Bool.and_self]
            refine ⟨hb_eq, ht_eq, fun j hj hjl => ?_⟩
            by_cases hjeq : j = idx.val
            · subst hjeq; rw [← hslv]; exact hinact_sl
            · exact hall j (by rw [hidx1v] at hj; omega) hjl
          · right
            exact ⟨by rw [hidx1v]; omega, hbl, hact, hteq⟩
      obtain ⟨out, hout, hout_le, hnone, hsome⟩ :=
        ih best1 turn1 idx1 (by rw [hidx1v]; omega) (by rw [hidx1v]; omega) hmin1 hinv1
      refine ⟨out, ?_, hout_le, hnone, hsome⟩
      simp only [hlt, ↓reduceIte, hsl, bind_ok]
      show (Std.bind (match sl.phase with
        | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) _) = _
      rw [hphase, bind_ok]
      show (Std.bind (if sl.phase.isActive && decide (sl.turn < bestTurn) then ok (idx, sl.turn) else ok (best, bestTurn)) _) = _
      rw [hstep_ok, bind_ok]
      show (Std.bind (idx + 1#usize) _) = _
      rw [hidx1, bind_ok]
      exact hout
    · have hge : count.val ≤ idx.val := by scalar_tac
      have hidx_eq : idx.val = count.val := by omega
      refine ⟨best, by simp only [hlt, ↓reduceIte], ?_, ?_, ?_⟩
      · rcases hinv with ⟨rfl, _, _⟩ | ⟨hlt, _⟩
        · exact le_refl _
        · omega
      · intro hbc j hj hjl
        rcases hinv with ⟨_, _, hall⟩ | ⟨hlt, _⟩
        · exact hall j (by omega) hjl
        · rw [hbc] at hlt; omega
      · intro hlt
        rcases hinv with ⟨rfl, _, _⟩ | ⟨_, hbl, hact, hteq⟩
        · omega
        · exact ⟨hbl, hact, fun j hj hjl haj => by rw [hteq]; exact hmin j (by omega) hjl haj⟩

theorem reasm_oldest_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hwf : ReasmWf mem r)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss) :
    ∃ out : Usize,
      reasm.Reassembly.oldest mem r = ok out ∧
      out.val ≤ r.count.val ∧
      (out = r.count → ∀ j, j < r.count.val → ∀ (hjl : j < ss.val.length),
        (ss.val[j]'hjl).phase.isActive = false) ∧
      (out.val < r.count.val → ∃ hol : out.val < ss.val.length,
        (ss.val[out.val]'hol).phase.isActive = true ∧
        ∀ j, j < r.count.val → ∀ (hjl : j < ss.val.length),
          (ss.val[j]'hjl).phase.isActive = true →
          (ss.val[out.val]'hol).turn.val ≤ (ss.val[j]'hjl).turn.val) := by
  obtain ⟨ss0, bs, hsl⟩ := hwf.memSlices
  have hss0 := hsl.slots_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨out, hout, hle, hnone, hsome⟩ :=
    oldest_loop_spec r.count ss hsl.count_le hsl.turns_valid r.count.val r.count r.count 0#usize
      (Nat.sub_le _ _) (Nat.zero_le _) (fun _ hj => by simp at hj)
      (Or.inl ⟨rfl, rfl, fun _ hj => by simp at hj⟩)
  refine ⟨out, ?_, hle, hnone, hsome⟩
  unfold reasm.Reassembly.oldest
  rw [hss, bind_ok]
  exact hout

end Engine

end IpLayerReassemble

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem index_mut_usize_inv {α : Type} {s : Slice α} {i : Usize} {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize s i = ok (x, back)) :
    ∃ (hlt : i.val < s.val.length), back = s.set i ∧ x = s.val[i.val]'hlt := by
  have inside : i.val < s.length := by
    unfold Slice.index_mut_usize Slice.index_usize at h
    obtain ⟨_, got, _⟩ := Library.bind_ok_inv h
    split at got
    · simp at got
    · rename_i found; have := (List.getElem?_eq_some_iff.mp found).1; simpa [Slice.length] using this
  obtain ⟨x', bk, w⟩ := IpLayerReassemble.slice_index_mut_ok s i inside
  have heq := w.ok_eq
  rw [h] at heq
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj heq
  exact ⟨by simpa [Slice.length] using inside, w.back_eq, w.x_eq⟩

private theorem put_last_in_loop_kept {count turn : Usize} :
    ∀ slots other slots', reasm.put_last_in_loop slots count turn other = ok slots' →
      ∃ hlen : slots'.val.length = slots.val.length,
        ∀ j (hj : j < slots'.val.length),
          slots'.val[j]'hj = { slots.val[j]'(by omega) with turn := (slots'.val[j]'hj).turn } := by
  apply reasm.put_last_in_loop.fixpoint_induct count turn
    (motive := fun f => ∀ slots other slots', f slots other = ok slots' →
      ∃ hlen : slots'.val.length = slots.val.length,
        ∀ j (hj : j < slots'.val.length),
          slots'.val[j]'hj = { slots.val[j]'(by omega) with turn := (slots'.val[j]'hj).turn })
  · exact Loop.answers_admissible2 _
  · intro f ih slots other slots' ran
    dsimp only at ran
    split at ran
    · obtain ⟨⟨sl, back⟩, hidx, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨nt, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨other1, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨hbound, hback_eq, hsl_eq⟩ := index_mut_usize_inv hidx
      obtain ⟨hlen, hfields⟩ := ih _ other1 slots' ran
      have hset_len : (back { sl with turn := nt }).val.length = slots.val.length := by
        rw [hback_eq, Slice.set_val_eq, List.length_set]
      refine ⟨hlen.trans hset_len, fun j hj => ?_⟩
      have hf := hfields j hj
      have hj1 : j < (back { sl with turn := nt }).val.length := by omega
      have hget : (back { sl with turn := nt }).val[j]'hj1 =
          (slots.val.set other.val { sl with turn := nt })[j]'(by rw [hback_eq, Slice.set_val_eq] at hj1; exact hj1) := by
        simp only [hback_eq, Slice.set_val_eq]
      rw [hf, hget]
      by_cases heq : j = other.val
      · subst heq; rw [List.getElem_set_self]; simp only [hsl_eq]
      · rw [List.getElem_set_ne (Ne.symm heq)]
    · cases Library.ok_inj ran; exact ⟨rfl, fun _ _ => rfl⟩

theorem put_last_slots (laws : MemLaws mem) {i : Usize}
    (ran : reasm.Reassembly.put_last mem r i = ok r') :
    r'.count = r.count ∧ SlotsKept mem r.slots r'.slots := by
  unfold reasm.Reassembly.put_last at ran
  obtain ⟨ss, hss, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨sl, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ss0, backS⟩, hmut, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨ss3, hpl, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  unfold reasm.put_last_in at hpl
  obtain ⟨ss1, hloop, hpl⟩ := Library.bind_ok_inv hpl
  obtain ⟨nt, _, hpl⟩ := Library.bind_ok_inv hpl
  obtain ⟨⟨sl1, back1⟩, hidx1, hpl⟩ := Library.bind_ok_inv hpl
  simp only [Std.uncurry_apply_pair] at hpl
  cases Library.ok_inj hpl
  obtain ⟨hlen1, hfields1⟩ := put_last_in_loop_kept ss0 0#usize ss1 hloop
  obtain ⟨hbound1, hback1, hsl1⟩ := index_mut_usize_inv hidx1
  obtain ⟨s0, b0, law⟩ := laws.lawSl.fields_at r.slots
  have hmut_eq := law.mut_eq
  rw [hmut] at hmut_eq
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut_eq
  have href0 := law.ref_eq
  have href_back := law.back_ref
  have hlen3 : (back1 { sl1 with turn := nt }).length = ss0.length := by
    simp only [Slice.length, hback1, Slice.set_val_eq, List.length_set]; exact hlen1
  have href3 := href_back (back1 { sl1 with turn := nt }) hlen3
  refine ⟨rfl, fun j slot get => ?_⟩
  obtain ⟨t, ht, hget⟩ := get
  rw [href3] at ht; cases Library.ok_inj ht
  set ss3 := back1 { sl1 with turn := nt }
  have hj3 : j < ss3.val.length := by
    cases h : ss3.val[j]? with
    | none => rw [h] at hget; cases hget
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hslot_eq : ss3.val[j]'hj3 = slot := by
    rw [List.getElem?_eq_getElem hj3] at hget; exact Option.some.inj hget
  have hj0 : j < ss0.val.length := by simp only [Slice.length] at hlen3; omega
  refine ⟨ss0.val[j]'hj0, ⟨ss0, href0, List.getElem?_eq_getElem hj0⟩, ?_, ?_⟩
  all_goals
    have hfeq : ss3.val[j]'hj3 = { ss0.val[j]'hj0 with turn := (ss3.val[j]'hj3).turn } := by
      have hj1 : j < ss1.val.length := by omega
      have hget3 : ss3.val[j]'hj3 = (ss1.val.set i.val { sl1 with turn := nt })[j]'(by
          simp only [ss3, hback1, Slice.set_val_eq] at hj3; exact hj3) := by
        simp only [ss3, hback1, Slice.set_val_eq]
      rw [hget3]
      by_cases heq : j = i.val
      · subst heq; rw [List.getElem_set_self, hsl1, hfields1 i.val hj1]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hfields1 j hj1
    rw [← hslot_eq, hfeq]
    first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact id

end IpLayerMoves
