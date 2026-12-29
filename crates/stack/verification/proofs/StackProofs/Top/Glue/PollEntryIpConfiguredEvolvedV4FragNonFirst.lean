import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import IpLayer.Lemmas.Reassemble.SlotSteps

/-! Non-first-fragment `SlotMatches` preservation helper for evolved IPv4
fragment reassembly (`v4_frag_nonfirst_slotMatches`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4FragNonFirst

variable {im : IpMemory}

/-- When a placed IPv4 fragment does not newly populate the zero-offset header
(`¬ (startU = 0#usize ∧ sl0.head = 0#usize)`), `SlotMatches` is preserved across
the `place` slice updates (`ss3`, `bs3`) with the updated `total`, `ecn`, and
`reach` fields. -/
theorem v4_frag_nonfirst_slotMatches
    {mCfg : HostConfig}
    {r0 : reasm.Reassembly im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {atIdx startU newTot newReach : Usize} {ecn' : U8}
    {ss0 ss3 : Slice reasm.Slot} {bs0 bs3 : Slice U8}
    {key : reasm.Key} {k : Key} {q_base : Reassembly} {g : Fragment}
    {z0 : Option Zero} {newLast : Option Nat}
    (hrinv0_align : r0.data_max.val % 8 = 0)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hsl0 : ReasmSlices (StackEffect.Tx.ipMem im) r0 ss0 bs0)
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
    SlotMatches mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new :=
  SlotMatches.placed_nonfirst4 hrinv0_align hat_lt0 hsl0 hvl0 hgath0 hkey0 hkv4 hmatch0 hG0 hg_start hfirst0
    hbs3l hss3_set hbs3_hd r_new hr_new htot1 hreach_new hfrags_new hblks_new hdat_new hecn'_fold hecn'_nmix
    hlw_new h3

end EvolvedV4FragNonFirst

#print axioms v4_frag_nonfirst_slotMatches

end StackGlue.Poll
