import IpLayer.Inv.Reasm.SlotMatches
import IpLayer.Lemmas.Reassemble.HoldsFirst

/-! # Two steps of a reassembly slot that keep `SlotMatches`

A slot whose reassembly is abandoned (`SlotMatches.abandoned`), and a slot that
takes an IPv4 fragment which is not the first to bring the header
(`SlotMatches.placed_nonfirst4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

namespace IpLayerReassemble

/-- Abandoning a reassembly keeps the rest of its slot: the slot's phase and the
reassembly's `abandoned` are all that change. -/
theorem SlotMatches.abandoned {cfg : HostConfig} {dataMax i : Nat} {bs : Slice U8} {sl : reasm.Slot}
    {k : Key} {q : FictionetSpec.Ip.Host.Reassembly} (h : SlotMatches cfg dataMax bs i sl k q) :
    SlotMatches cfg dataMax bs i { sl with phase := .Abandoned } k { q with abandoned := true } := by
  refine SlotMatches.frame h [.slot .phase, .entry .abandoned] (fun p hp => ?_) (fun f hf => ?_)
  · rcases p with p | p | _ | _
    · cases p <;> first | (exfalso; revert hp; decide) | rfl
    · cases p <;> first | (exfalso; revert hp; decide) | rfl
    · rfl
    · rfl
  cases f
  all_goals try (exfalso; revert hf; decide)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact fun hc => by cases hc
  · exact fun hc => by cases hc

/-- When a placed IPv4 fragment does not newly populate the zero-offset header
(`¬ (startU = 0#usize ∧ sl0.head = 0#usize)`), `SlotMatches` is preserved across
the `place` slice updates (`ss3`, `bs3`) with the updated `total`, `ecn`, and
`reach` fields. -/
theorem SlotMatches.placed_nonfirst4
    {mCfg : HostConfig}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {atIdx startU newTot newReach : Usize} {ecn' : U8}
    {ss0 ss3 : Slice reasm.Slot} {bs0 bs3 : Slice U8}
    {key : reasm.Key} {k : Key} {q_base : Reassembly} {g : Fragment}
    {z0 : Option Zero} {newLast : Option Nat}
    (hrinv0_align : r0.data_max.val % 8 = 0)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hsl0 : ReasmSlices mem r0 ss0 bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hkv4 : key.version = .V4)
    (hmatch0 : SlotMatches mCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) k q_base)
    (hG0 : SlotGathering (destined4 mCfg) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) q_base)
    (hg_start : g.start = startU.val)
    (hfirst0 : ¬ (startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize))
    (hbs3l : bs3.length = bs0.length)
    (hss3_set : ss3.val = ss0.val.set atIdx.val
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos →
      pos < slotBase r0.data_max.val atIdx.val + 128 → bs3.val[pos]? = bs0.val[pos]?)
    (r_new : Reassembly)
    (hr_new : r_new = { q_base with
      fragments := q_base.fragments ++ [g]
      last := newLast
      zero := match q_base.zero with | some z => some z | none => if g.start = 0 then z0 else none })
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨
      (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧
      f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧ (f.more = false → r_new.last = some f.finish))
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : HoldsFirst bs3 (slotBase r0.data_max.val atIdx.val + 128) r_new.fragments)
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : ecn'.val &&& 9 ≠ 9)
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (h3 : atIdx.val < ss3.val.length) :
    SlotMatches mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new := by
  subst hr_new
  have h3eq : ss3.val[atIdx.val]'h3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
    simp only [hss3_set, List.getElem_set_self]
  have hzr_eq : (match q_base.zero with | some z => some z | none => if g.start = 0 then z0 else none) = q_base.zero := by
    by_cases hs0 : startU = 0#usize
    · have hne0 : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
      have hsome : q_base.zero ≠ none := fun hn => hne0 (UScalar.eq_of_val_eq (hG0.head_zero_iff.mpr hn))
      cases hqz : q_base.zero with | none => exact absurd hqz hsome | some _ => rfl
    · have hgn0 : g.start ≠ 0 := by rw [hg_start]; intro h0; exact hs0 (UScalar.eq_of_val_eq h0)
      cases hqz : q_base.zero with | none => simp [hgn0] | some _ => rfl
  have hsame_hd : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
      slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
    have h60 : (ss0.val[atIdx.val]'hvl0).head.val ≤ 128 := by
      have := (hsl0.slot_wf atIdx.val hat_lt0).headBound (by rw [hgath0]; intro hc; cases hc); omega
    have hblen0 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
      have hfit := hsl0.memory_fit; simp only [Slice.length] at hfit
      have hsb : (atIdx.val + 1) * slotBytesNat r0.data_max.val ≤ bs0.val.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) (Nat.le_of_add_right_le hfit)
      rw [Nat.add_mul, Nat.one_mul] at hsb
      have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
      unfold slotBytesNat at hsb; unfold slotBase slotBytesNat; omega
    have hbs3l' : bs3.val.length = bs0.val.length := by simpa [Slice.length] using hbs3l
    unfold slotHeadBytes List.slice
    refine List.ext_getElem (by simp only [List.length_take, List.length_drop, hbs3l']) fun j hj1 hj2 => ?_
    have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by rw [List.length_take, List.length_drop] at hj1; omega
    have hget := hbs3_hd (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
    simp only [List.getElem_take, List.getElem_drop, hget]
  refine SlotMatches.frame hmatch0 [.slot .total, .slot .ecn, .slot .reach, .entry .fragments,
      .entry .last, .entry .zero, .bytes] (fun p hp => ?_) (fun f hf => ?_)
  · rcases p with p | p | _ | _
    · cases p <;> first
        | (exfalso; revert hp; decide)
        | (show _ = _; rw [h3eq])
    · cases p <;> first
        | (exfalso; revert hp; decide)
        | rfl
    · rfl
    · exfalso; revert hp; decide
  cases f
  all_goals try (exfalso; revert hf; decide)
  · exact fun _ => hlw_new
  exact fun _ => {
      total_last := by rw [h3eq]; exact htot1, reach_eq := by rw [h3eq]; exact hreach_new
      fragments_ok := hfrags_new, blocks_marked := hblks_new, data_held := hdat_new
      ecn_eq := by rw [h3eq]; exact hecn'_fold, ecn_no_mix := by rw [h3eq]; exact hecn'_nmix
      head_zero_iff := by rw [h3eq]; simpa only [hzr_eq] using hG0.head_zero_iff
      headless := fun none_ f mem => by
        rw [hzr_eq] at none_
        rcases List.mem_append.mp mem with old | new
        · exact hG0.headless none_ f old
        · rw [List.mem_singleton.mp new, hg_start]
          exact fun zero => hfirst0 ⟨UScalar.eq_of_val_eq zero, UScalar.eq_of_val_eq (hG0.head_zero_iff.mpr none_)⟩
      zero_kept := fun z hz => by
        dsimp only at hz; rw [hzr_eq] at hz; rw [h3eq]; dsimp only
        have hzk := hG0.zero_kept z hz
        have hv40 : (ss0.val[atIdx.val]'hvl0).key.version = .V4 := by rw [hkey0, hkv4]
        refine ⟨hzk.1, hzk.2.1, hzk.2.2.1, ?_⟩
        have h4 := hzk.2.2.2; rw [hv40] at h4 ⊢
        refine ⟨by rw [hsame_hd]; exact h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1,
          h4.2.2.2.2.2.1.append [g], h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        simp only [List.map_append]; exact List.mem_append_left _ h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      zero_source_route := fun hv4' z hz => by
        dsimp only at hz; rw [hzr_eq] at hz; rw [h3eq] at hv4'; exact hG0.zero_source_route hv4' z hz }

end IpLayerReassemble
