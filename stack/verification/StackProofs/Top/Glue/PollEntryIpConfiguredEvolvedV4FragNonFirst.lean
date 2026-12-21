import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import IpLayer.Lemmas.Reassemble.SlotSteps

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
    {mCfg : HostConfig}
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
    (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r_new.fragments, ∃ u : U8,
        bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv))
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : ecn'.val &&& 9 ≠ 9)
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (h3 : atIdx.val < ss3.val.length) :
    SlotMatches mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new :=
  SlotMatches.placed_nonfirst4 hrinv0_align hat_lt0 hsl0 hvl0 hgath0 hkey0 hkv4 hmatch0 hG0 hg_start hfirst0
    hbs3l hss3_set hbs3_hd r_new hr_new htot1 hreach_new hfrags_new hblks_new hdat_new hecn'_fold hecn'_nmix
    hlw_new h3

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
