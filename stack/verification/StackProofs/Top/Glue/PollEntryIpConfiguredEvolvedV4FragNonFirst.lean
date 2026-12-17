import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers

/-! Non-first-fragment `SlotMatches` preservation helper for evolved IPv4
fragment reassembly (`v4_frag_nonfirst_slotMatches`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4FragNonFirst

variable {R MB : Usize}

/-- When a placed IPv4 fragment does not newly populate the zero-offset header
(`¬ (startU = 0#usize ∧ sl0.head = 0#usize)`), `SlotMatches` is preserved across
the `place` slice updates (`ss3`, `bs3`) with the updated `total`, `ecn`, and
`reach` fields. -/
theorem v4_frag_nonfirst_slotMatches
    {mCfg : HostConfig} {life : Key → Nat}
    {r0 : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {atIdx startU newTot newReach : Usize} {ecn' : U8}
    {ss0 ss3 : Slice reasm.Slot} {bs0 bs3 : Slice U8}
    {key : reasm.Key} {k : Key} {q_base : Reassembly} {g : Fragment}
    {z0 : Option Zero} {newLast : Option Nat}
    (hrinv0_align : r0.data_max.val % 8 = 0)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hsl0 : ReasmSlices (StackEffect.Tx.ipMem R MB) r0 ss0 bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hkv4 : key.version = .V4)
    (hmatch0 : SlotMatches (life := life) mCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) k q_base)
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
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : ecn'.val &&& 9 ≠ 9)
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (h3 : atIdx.val < ss3.val.length) :
    SlotMatches (life := life) mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new := by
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
        Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hfit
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
  exact {
    keyCanon := by rw [h3eq]; exact hmatch0.keyCanon
    keyEq := by rw [h3eq]; exact hmatch0.keyEq
    deadlineEq := by rw [h3eq]; exact hmatch0.deadlineEq
    firstEq := by rw [h3eq]; exact hmatch0.firstEq
    timeoutEq := by rw [h3eq]; exact hmatch0.timeoutEq
    phaseMatch := by rw [h3eq]; exact hmatch0.phaseMatch
    gathering := fun _ => {
      total_last := by rw [h3eq]; exact htot1, reach_eq := by rw [h3eq]; exact hreach_new
      fragments_ok := hfrags_new, blocks_marked := hblks_new, data_held := hdat_new
      ecn_eq := by rw [h3eq]; exact hecn'_fold, ecn_no_mix := by rw [h3eq]; exact hecn'_nmix
      head_zero_iff := by rw [h3eq]; simpa only [hzr_eq] using hG0.head_zero_iff
      zero_kept := fun z hz => by
        dsimp only at hz; rw [hzr_eq] at hz; rw [h3eq]; dsimp only
        have hzk := hG0.zero_kept z hz
        have hv40 : (ss0.val[atIdx.val]'hvl0).key.version = .V4 := by rw [hkey0, hkv4]
        refine ⟨hzk.1, hzk.2.1, hzk.2.2.1, ?_⟩
        have h4 := hzk.2.2.2; rw [hv40] at h4 ⊢
        refine ⟨by rw [hsame_hd]; exact h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1,
          h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        simp only [List.map_append]; exact List.mem_append_left _ h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      zero_source_route := fun hv4' z hz => by
        dsimp only at hz; rw [hzr_eq] at hz; rw [h3eq] at hv4'; exact hG0.zero_source_route hv4' z hz }
    lastWitness := fun _ => hlw_new }

/-- Block-bitmap and data-byte preservation after placing a fragment `g` into
slot `atIdx` of `r0` (producing `bs3`). -/
theorem v4_frag_placed_blocks_data
    {mCfg : HostConfig}
    {r0 : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {atIdx startU endU : Usize} {writes : Bool}
    {sl0 : reasm.Slot} {bs0 bs3 data : Slice U8}
    {q_base r_new : Reassembly} {g : Fragment}
    (hG0 : SlotGathering (destined4 mCfg) r0.data_max.val bs0 atIdx.val sl0 q_base)
    (hend_eq : endU.val = startU.val + data.len.val)
    (hg_start : g.start = startU.val)
    (hg_finish : g.finish = endU.val)
    (hg_bytes : g.bytes = wire data.val)
    (hr_frags : r_new.fragments = q_base.fragments ++ [g])
    (hkept : writes = false → ∀ pos, startU.val ≤ pos → pos < endU.val →
      ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish)
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if writes = true ∧ startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (hbs3_bk : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
        if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
        else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]?)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧
      f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧ (f.more = false → r_new.last = some f.finish)) :
    (∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish) ∧
    (∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv)) := by
  constructor
  · intro b hb; rw [hbs3_bk b hb]
    by_cases hhit : startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val
    · simp only [hhit.1, hhit.2.1, hhit.2.2, and_self, ↓reduceIte, true_iff]
      exact ⟨g, by rw [hr_frags]; exact List.mem_append_right _ List.mem_cons_self,
        by rw [hg_start, hg_finish]; exact hhit.1,
        by rw [hg_start]; exact hhit.2.1, by rw [hg_finish]; exact hhit.2.2⟩
    · simp only [hhit, ↓reduceIte, hG0.blocks_marked b hb]
      constructor
      · rintro ⟨f, hf, h1, h2, h3⟩; exact ⟨f, by rw [hr_frags]; exact List.mem_append_left _ hf, h1, h2, h3⟩
      · rintro ⟨f, hf, h1, h2, h3⟩
        rw [hr_frags, List.mem_append, List.mem_singleton] at hf
        rcases hf with hmo | rfl
        · exact ⟨f, hmo, h1, h2, h3⟩
        · rw [hg_start] at h1 h2; rw [hg_finish] at h1 h3; exact absurd ⟨h1, h2, h3⟩ hhit
  · rintro pos ⟨f0, hf0, hlo0, hhi0⟩
    have hpos_lt : pos < r0.data_max.val := by have := (hfrags_new f0 hf0).2.2.1; omega
    rw [hbs3_dt pos hpos_lt]
    by_cases hin : writes = true ∧ startU.val ≤ pos ∧ pos < endU.val
    · simp only [hin]
      have hidx_d : pos - startU.val < data.val.length := by
        have hlen := Slice.len_val data; simp only [Slice.length] at hlen; omega
      refine ⟨g, by rw [hr_frags]; exact List.mem_append_right _ List.mem_cons_self,
        data.val[pos - startU.val]'hidx_d, List.getElem?_eq_getElem hidx_d, ?_⟩
      unfold Fragment.byteAt
      simp only [hg_start, hin.2.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map,
        List.getElem?_eq_getElem hidx_d, Option.map_some]
    · simp only [hin, ↓reduceIte]
      have hex_old : ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
        rw [hr_frags, List.mem_append, List.mem_singleton] at hf0
        rcases hf0 with hmo | rfl
        · exact ⟨f0, hmo, hlo0, hhi0⟩
        · rw [hg_start] at hlo0; rw [hg_finish] at hhi0
          exact hkept (Bool.eq_false_iff.mpr (fun hw => hin ⟨hw, hlo0, hhi0⟩)) pos hlo0 hhi0
      obtain ⟨f', hf', u, hu, hfb⟩ := hG0.data_held pos hex_old
      exact ⟨f', by rw [hr_frags]; exact List.mem_append_left _ hf', u, hu, hfb⟩

end EvolvedV4FragNonFirst

#print axioms v4_frag_nonfirst_slotMatches
#print axioms v4_frag_placed_blocks_data

end StackGlue.Poll
