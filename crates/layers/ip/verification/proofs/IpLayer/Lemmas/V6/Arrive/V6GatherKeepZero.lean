import IpLayer.Lemmas.V6.Arrive.V6GatherRun
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Inv.Reasm.SlotMatches

/-! # The slot of an IPv6 datagram after one more fragment

This file: `reach_gt_exists`, `reach_append_singleton`, `foldl_or_append_singleton`, `v6_gather_keep_zero_spec`,
`v6_gather_nonfirst_slot_match`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem reach_gt_exists (frags : List Fragment) (n : Nat) :
    n < (frags.map Fragment.finish).foldr max 0 →
      ∃ f ∈ frags, n < f.finish := by
  induction frags with
  | nil => intro hlt; simp at hlt
  | cons f fs ih =>
    intro hlt
    simp only [List.map_cons, List.foldr_cons] at hlt
    by_cases hf : n < f.finish
    · exact ⟨f, List.mem_cons_self, hf⟩
    · obtain ⟨f', hm', hlt'⟩ := ih (by omega)
      exact ⟨f', List.mem_cons_of_mem _ hm', hlt'⟩

theorem reach_append_singleton (frags : List Fragment) (g : Fragment) :
    ((frags ++ [g]).map Fragment.finish).foldr max 0 =
      max ((frags.map Fragment.finish).foldr max 0) g.finish := by
  induction frags with
  | nil => simp
  | cons f fs ih =>
    simp only [List.cons_append, List.map_cons, List.foldr_cons, ih]
    omega

theorem foldl_or_append_singleton (codes : List Nat) (c : Nat) :
    (codes ++ [c]).foldl (fun acc x => acc ||| 2 ^ x) 0 =
      (codes.foldl (fun acc x => acc ||| 2 ^ x) 0) ||| 2 ^ c := by
  rw [List.foldl_append]; rfl

/-! ## Keeping the header of the fragment at offset zero -/

/-- What `v6.join` leaves when it keeps the headers of the first fragment: the table `r5`, its slots `ss5` and memory
`bs4`, with the slot at `atIdx` matching `r_new`. -/
structure GatherKeepZeroPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables host : HostConfig)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (f : fictionet_proto_ip.ipv6.Fragment) (head : Slice U8) (atIdx : Usize)
    (r0 r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key)
    (k : FictionetSpec.Ip.Host.Key) (r_new : FictionetSpec.Ip.Host.Reassembly)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8) (hvl0 : atIdx.val < ss0.val.length)
    (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss5 : Slice reasm.Slot) (bs4 : Slice U8) : Prop where
  run : ∀ {whole}, reasm.Reassembly.complete mem r5 atIdx = ok whole →
    v6.join mem r1 atIdx .In f h cast head = ok (whole, r5)
  wf : ReasmWf mem r5
  count : r5.count = r0.count
  data_max : r5.data_max = r0.data_max
  earliest : r5.earliest = r0.earliest
  holding : r5.holding = r0.holding
  slots_ok : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5
  memory_ok : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r5.memory = ok bs4
  slots_len : ss5.length = ss0.length
  memory_len : bs4.length = bs0.length
  slots_other : (∀ (h5l : ss5.length = ss0.length) i (hi : i < ss5.val.length), i ≠ atIdx.val →
      ss5.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at h5l; omega))
  slot_at : (∀ (h5 : atIdx.val < ss5.val.length),
      (ss5.val[atIdx.val]'h5).phase = .Gathering ∧
      (ss5.val[atIdx.val]'h5).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
      (ss5.val[atIdx.val]'h5).key = key ∧
      (ss5.val[atIdx.val]'h5).turn = (ss0.val[atIdx.val]'hvl0).turn)
  memory_other : (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs4.val[pos]? = bs0.val[pos]?)
  slot_matches : (∀ (h5 : atIdx.val < ss5.val.length),
      SlotMatches tables r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new)
  zero_stored : (∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 host) z)
  zero_destination : (∀ z, r_new.zero = some z → destination6 z.header = destination6 (wire p.val))

/-- **The first fragment.** `v6.join` keeps its headers, its Fragment header and what the link and the header before it
said, and the slot matches the reassembly with it. -/
theorem v6_gather_keep_zero_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables host : HostConfig)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f i1 : Usize) (f : fictionet_proto_ip.ipv6.Fragment)
    (h40_atf : 40 ≤ at_f.val) (hatf_128 : at_f.val ≤ 128)
    (hi1_val : i1.val = at_f.val + 8) (hi1_le_end : at_f.val + 8 ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hlim_eq : h.end.val = limit6 (wire p.val))
    (hfld_pos : h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val))
    (hv6_p : v6Version (wire p.val) = 6)
    (haddr : Addressed6 host (wire p.val))
    (hf_next : f.next_header.val = fragNext (wire p.val) at_f.val)
    (hinv_insp : v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val))
    (hinv_fext : ∃ e ∈ (ipv6Walk (protocolConfig6 host) ((wire p.val).take (limit6 (wire p.val)))).exts,
      ∃ i, e.ext = .fragment 0 true i)
    (hinv_shift :
      chainUpperBy true (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
        (chainUpperBy true (fragNext (wire p.val) at_f.val) 0 (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map
          (fun pr => (pr.1, pr.2 + at_f.val + 8)))
    (data head : Slice U8) {start : Usize} (first : start = 0#usize) (reads : GatherReads p h at_f f start i1 data)
    (heads : HeadReads p h at_f i1 data head)
    (hdata_val : data.val = p.val.slice (at_f.val + 8) h.end.val)
    (hdata_len : data.length = h.end.val - (at_f.val + 8))
    (atIdx : Usize) (r0 r1 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (fits : JoinFits mem p f start data atIdx r1 r3)
    (hdata_le_dm : data.length ≤ r0.data_max.val)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hkey_eq : keyOf key = k)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (hrnew_z : r_new.zero = some (zero6of host (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast)))
    (g : Fragment)
    (hg_start : g.start = 0) (hg_fin : g.finish = data.length) (hg_more : g.more = true)
    (hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4)
    (hg_mem : g ∈ r_new.fragments)
    (ss0 bs0 ss3 bs3 : Slice _)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hhd0_u : (ss0.val[atIdx.val]'hvl0).head = 0#usize)
    (hwf3 : ReasmWf mem r3)
    (hat_lt3 : atIdx.val < r3.count.val)
    (hcnt3 : r3.count = r0.count) (hdm3 : r3.data_max = r0.data_max) (hearl3 : r3.earliest = r0.earliest)
    (hhold3 : r3.holding = r0.holding)
    (hss3 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss3)
    (hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3)
    (hss3_len : ss3.length = ss0.length) (hbs3_len : bs3.length = bs0.length)
    (newTot : Usize) (ecn' : U8) (newReach : Usize)
    (hdata_le_nr : data.length ≤ newReach.val)
    (hss3_set : ss3.val = ss0.val.set atIdx.val
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if pos < data.length then data.val[pos]?
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : HoldsFirst bs3 (slotBase r0.data_max.val atIdx.val + 128) r_new.fragments)
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9)
    (q0 : FictionetSpec.Ip.Host.Reassembly)
    (hm0 : SlotMatches tables r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0)
      (keyOf key) q0)
    (hq0 : ∀ p ∈ [IpRecord.EntryPart.first, .deadline, .abandoned], p.Same q0 r_new) :
    ∃ (r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss5 : Slice reasm.Slot) (bs4 : Slice U8),
      GatherKeepZeroPost mem tables host cast p h f head atIdx r0 r1 key k r_new ss0 bs0 hvl0
        r5 ss5 bs4 := by
  have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
  have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
      { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
    simp only [hss3_set, List.getElem_set_self]
  have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
    rw [hx, hxv]
  have hsl3_hd0 : (ss3.val[atIdx.val]'hvl3).head = 0#usize := by rw [hsl3_eq]; exact hhd0_u
  obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := at_f } p (by show at_f.val ≤ p.length; omega))
  dsimp only at hs2v hs2l
  have hgath3 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
      ∀ (h0 : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h0).phase = .Gathering := by
    intro ssx hssx h0; rw [hss3, Result.ok.injEq] at hssx; subst hssx; rw [hsl3_eq]; exact hgath0
  obtain ⟨r4, hkeep_post⟩ :=
    reasm_keep_headers_spec mem r3 atIdx s2 hwf3 hat_lt3 (by omega) hgath3
  have hkeep := hkeep_post.ok_eq
  have hwf4 := hkeep_post.wf
  have hcnt4 := hkeep_post.count_eq
  have hdm4 := hkeep_post.data_max_eq
  have hhold4 := hkeep_post.holding_eq
  have hearl4 := hkeep_post.earliest_eq
  have hkeep_rel := hkeep_post.slices_after
  obtain ⟨ss4, bs4, hsl4⟩ := hwf4.memSlices
  have hss4 := hsl4.slots_ref
  have hbs4 := hsl4.memory_ref
  have hcnt4_le := hsl4.count_le
  have hblen4 := hsl4.memory_fit
  have hswfs4 := hsl4.slot_wf
  have hheld4 := hsl4.held_iff
  have huniq4 := hsl4.keys_distinct
  obtain ⟨hss4_len, hbs4_len, hss4_set, hbs4_head, hbs4_tail, hbs4_ot⟩ :=
    hkeep_rel ss3 bs3 ss4 bs4 hss3 hbs3 hss4 hbs4
  have hss4_val := hss4_set hvl3
  have hvl4 : atIdx.val < ss4.val.length := by simp only [Slice.length] at hss4_len; omega
  obtain ⟨ss4_0, backS4, hss4_0, hmutS4, hbackS4⟩ := hwf4.laws.1 r4.slots
  rw [hss4, Result.ok.injEq] at hss4_0; subst hss4_0
  obtain ⟨⟨sl4, backIdx4⟩, hidxMut4, hsl4_eq, hbackIdx4⟩ := ok_of_spec
    (Slice.index_mut_usize_spec ss4 atIdx (by simpa [Slice.length] using hvl4))
  obtain ⟨s5_f, hs5_f, hs5_fv, hs5_fl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_f, «end» := i1 } p
      (by show at_f.val ≤ i1.val; omega) (by show i1.val ≤ p.length; omega))
  dsimp only at hs5_fv hs5_fl
  have hs5_len8 : s5_f.length = 8 := by omega
  obtain ⟨s6_c, hs6_c, hs6_eq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sl4.zero_quote.to_slice s5_f
      (by simp [Array.to_slice, Slice.length, hs5_len8]))
  let zq' := Array.from_slice sl4.zero_quote s6_c
  have hzq'_val : zq'.val = s5_f.val := by
    have h1 := Array.from_slice_val sl4.zero_quote s6_c (by rw [show s6_c.val.length = s6_c.length from rfl, hs6_eq]; simp [hs5_len8])
    rw [h1, hs6_eq]
  let sl5 : reasm.Slot := { sl4 with zero := Slice.len data, cast := cast, next := f.next_header, field := h.field, zero_quote := zq' }
  let ss5 := backIdx4 sl5
  let r5 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { r4 with slots := backS4 ss5 }
  have hss5_val : ss5.val = ss4.val.set atIdx.val sl5 := by
    dsimp only [ss5]; rw [hbackIdx4]; exact Slice.set_val_eq ss4 atIdx sl5
  have hss5_len : ss5.length = ss4.length := by simp only [Slice.length, hss5_val, List.length_set]
  have hss5_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r5.slots = ok ss5 :=
    hbackS4 ss5 hss5_len
  have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
  have hsl4_fields : sl4 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach, head := Slice.len s2 } := by
    simp only [hsl4_eq, hss4_val, List.getElem_set_self, hsl3_eq]
  have hsl4_gath : sl4.phase = .Gathering := by rw [hsl4_fields]; exact hgath0
  have hsl4_nf : sl4.phase ≠ .Free := by rw [hsl4_gath]; intro hc; cases hc
  have hwf5 : ReasmWf mem r5 := by
    refine hwf4.with_slots hsl4 ss5 ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid
    case turnsValid =>
      exact hsl4.turns_valid.of_same (by simp only [Slice.length] at hcnt4_le; omega) fun i hi hl hl' => by
        rw [show ss5.val[i]'hl' = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hl') by
          simp only [hss5_val]]
        by_cases hieq : i = atIdx.val
        · subst hieq; rw [List.getElem_set_self]; show sl4.turn = _; exact congrArg reasm.Slot.turn hsl4_eq
        · rw [List.getElem_set_ne (Ne.symm hieq)]
    case slotsRef => exact hss5_ref
    case countLe => rw [hss5_len]; exact hcnt4_le
    case slotWf =>
      intro i hi hili
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]
        have hwas := hswfs4 atIdx.val hi
        refine hwas.frame [.slot .zero, .slot .cast, .slot .next, .slot .field,
          .slot .zeroQuote] (by reasm_same [hsl4_eq]) ?_
        reasm_rest
        case zeroBound =>
          exact fun _ => by show data.length ≤ sl4.reach.val; rw [hsl4_fields]; exact hdata_le_nr
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hswfs4 i hi
    case heldIff =>
      intro i hi hili
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]; dsimp only [sl5]; rw [hsl4_eq]; exact hheld4 atIdx.val hi
      · rw [List.getElem_set_ne (Ne.symm hieq)]; exact hheld4 i hi
    case keysDistinct =>
      intro i j hi hj hili hilj hne hacti hactj
      rw [show ss5.val[i]'hili = (ss4.val.set atIdx.val sl5)[i]'(by rw [← hss5_val]; exact hili) by simp only [hss5_val]] at hacti ⊢
      rw [show ss5.val[j]'hilj = (ss4.val.set atIdx.val sl5)[j]'(by rw [← hss5_val]; exact hilj) by simp only [hss5_val]] at hactj ⊢
      by_cases hii : i = atIdx.val
      · subst hii; rw [List.getElem_set_self] at hacti ⊢; rw [List.getElem_set_ne hne] at hactj ⊢
        dsimp only [sl5] at hacti ⊢; rw [hsl4_eq] at hacti ⊢; exact huniq4 atIdx.val j hi hj hne hacti hactj
      · by_cases hji : j = atIdx.val
        · subst hji; rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_self] at hactj ⊢
          dsimp only [sl5] at hactj ⊢; rw [hsl4_eq] at hactj ⊢; exact huniq4 i atIdx.val hi hj hne hacti hactj
        · rw [List.getElem_set_ne (Ne.symm hii)] at hacti ⊢; rw [List.getElem_set_ne (Ne.symm hji)] at hactj ⊢
          exact huniq4 i j hi hj hne hacti hactj
  have hhead_bs4 : slotHeadBytes bs4 r0.data_max.val atIdx.val at_f.val = s2.val := by
    rw [← hs2l]; simpa [hdm3] using hbs4_head
  have hbs4_data_same : ∀ pos < r0.data_max.val,
      bs4.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := by
    intro pos hpos
    exact hbs4_tail (slotBase r0.data_max.val atIdx.val + 128 + pos)
      (by rw [hdm3]; omega)
      (by rw [hdm3]; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul]; omega)
  have hbs4_blk_same : ∀ b < r0.data_max.val / 8,
      bs4.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := by
    intro b hb
    have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
    exact hbs4_tail (slotBlocksOff r0.data_max.val atIdx.val + b)
      (by rw [hdm3]; unfold slotBlocksOff; omega)
      (by rw [hdm3]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil]; omega)
  have hslot_data_eq : slotDataBytes bs4 r0.data_max.val atIdx.val data.length = data.val := by
    unfold slotDataBytes
    have hsb4 : slotBase r0.data_max.val atIdx.val + 128 + data.length ≤ bs4.val.length := by
      have hat_lt4 : atIdx.val < r4.count.val := by rw [hcnt4]; exact hat_lt3
      have hbl := Nat.le_trans (Nat.mul_le_mul_right (slotBytesNat r4.data_max.val) hat_lt4) (Nat.le_of_add_right_le hblen4)
      have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
      unfold slotBase slotBytesNat at hbl ⊢; rw [hdm4, hdm3] at hbl; rw [Nat.succ_mul, hceil] at hbl; rw [hceil]
      simp only [Slice.length] at hbl; omega
    apply List.ext_getElem
    · rw [List.slice_length]; have : data.val.length = data.length := rfl; omega
    · intro j hj1 hj2
      have hj_lt : j < data.length := by simpa [Slice.length] using hj2
      have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
        (slotBase r0.data_max.val atIdx.val + 128 + data.length) j bs4.val ⟨hsb4, by omega⟩
      have h2 := hbs4_data_same j (by omega)
      have h3 := hbs3_dt j (by omega)
      simp only [hj_lt, ↓reduceIte] at h3
      rw [List.getElem?_eq_getElem hj1] at h1
      rw [List.getElem?_eq_getElem hj2] at h3
      exact Option.some.inj (h1.trans (h2.trans h3))
  have hs2_w : wire s2.val = (wire p.val).take at_f.val := by
    rw [hs2v]; unfold List.slice; simp [List.drop_zero, wire_take]
  have hzq'_w : wire zq'.val = ((wire p.val).drop at_f.val).take 8 := by
    rw [hzq'_val, hs5_fv, hi1_val]; unfold List.slice; simp [wire_take, wire_drop]
  have hdata_w : wire data.val = ((wire p.val).drop (at_f.val + 8)).take (h.end.val - (at_f.val + 8)) := by
    rw [hdata_val]; unfold List.slice; simp [wire_take, wire_drop]
  have hcat_inv : wire s2.val ++ wire zq'.val ++ wire data.val = (wire p.val).take (limit6 (wire p.val)) := by
    rw [hs2_w, hzq'_w, hdata_w, ← hlim_eq]
    have hsplit1 : (wire p.val).take at_f.val ++ ((wire p.val).drop at_f.val).take 8 = (wire p.val).take (at_f.val + 8) := by
      have := List.take_add (l := wire p.val) (i := at_f.val) (j := 8); exact this.symm
    have hsplit2 : (wire p.val).take (at_f.val + 8) ++ ((wire p.val).drop (at_f.val + 8)).take (h.end.val - (at_f.val + 8)) =
        (wire p.val).take h.end.val := by
      have := List.take_add (l := wire p.val) (i := at_f.val + 8) (j := h.end.val - (at_f.val + 8))
      rw [show at_f.val + 8 + (h.end.val - (at_f.val + 8)) = h.end.val by omega] at this
      exact this.symm
    rw [hsplit1, hsplit2]
  have hmatch5_sl5 : SlotMatches tables r0.data_max.val bs4 atIdx.val sl5 k r_new := by
    dsimp only [sl5]
    refine SlotMatches.frame hm0 [.slot .total, .slot .ecn, .slot .reach, .slot .head, .slot .zero,
        .slot .cast, .slot .next, .slot .field, .slot .zeroQuote, .entry .fragments, .entry .last, .entry .zero, .bytes]
      (fun p hp => ?_) (fun f hf => ?_)
    · rcases p with p | p | _ | _
      · cases p <;> first
          | (exfalso; revert hp; decide)
          | (show _ = _; rw [hsl4_fields])
      · cases p <;> first
          | (exfalso; revert hp; decide)
          | exact hq0 .first (by decide)
          | exact hq0 .deadline (by decide)
          | exact hq0 .abandoned (by decide)
      · exact hkey_eq.symm
      · exfalso; revert hp; decide
    cases f
    all_goals try (exfalso; revert hf; decide)
    · exact fun _ => hlw_new
    intro _
    refine
      { total_last := by show (sl4.total = _ ∧ _) ∨ _; rw [hsl4_fields]; exact htot1
        reach_eq := by show sl4.reach.val = _; rw [hsl4_fields]; exact hreach_new
        fragments_ok := hfrags_new
        blocks_marked := fun b hb => by rw [hbs4_blk_same b hb]; exact hblks_new b hb
        data_held := hdat_new.same (fun f hf => (hfrags_new f hf).2.2.1) hbs4_data_same
        ecn_eq := by show sl4.ecn.val = _; rw [hsl4_fields]; exact hecn'_fold
        ecn_no_mix := by show (sl4.ecn.val &&& 9) ≠ 9; rw [hsl4_fields]; exact hecn'_nmix
        head_zero_iff :=
          ⟨fun h0 => by
            change sl4.head.val = 0 at h0; rw [hsl4_fields] at h0; dsimp only at h0
            rw [Slice.len_val, hs2l] at h0; omega,
           fun h0 => by rw [hrnew_z] at h0; cases h0⟩
        headless := fun none_ => nomatch hrnew_z.symm.trans none_
        zero_source_route := fun hv => by
          change sl4.key.version = .V4 at hv
          rw [hsl4_fields] at hv
          change (ss0.val[atIdx.val]'hvl0).key.version = .V4 at hv
          rw [hkey0, hkv6] at hv
          cases hv
        zero_kept := fun z hz => ?_ }
    rw [hrnew_z, Option.some.injEq] at hz; subst hz
    have hsl4_hd : sl4.head.val = at_f.val := by rw [hsl4_fields]; dsimp only; rw [Slice.len_val, hs2l]
    have hsl4_key : sl4.key = key := by rw [hsl4_fields]; exact hkey0
    refine ⟨by show 0 < sl4.head.val; omega, by show sl4.head.val ≤ 128; omega,
      by show (cast != .Unicast) = (linkOf cast != .unicast); cases cast <;> simp [linkOf, bne], ?_⟩
    rw [hsl4_key, hkv6]; dsimp only [zero6of]
    refine ⟨hdata_le_dm, hf_next, rfl,
      by rw [hsl4_hd, hhead_bs4, hs2_w, hf_next],
      by rw [hsl4_hd, hhead_bs4, show (Slice.len data).val = data.length from rfl, hslot_data_eq, hcat_inv],
      ?_, ⟨g, hg_mem, hg_start, hg_fin, hg_more⟩⟩
    have hb1 : byteAt (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) 1 =
        byteAt (wire p.val) 1 := by
      unfold byteAt
      rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega),
        List.getElem?_take_of_lt (by omega)]
    rw [hb1]; exact List.mem_map.mpr ⟨g, hg_mem, hg_ecn⟩
  have hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 host) z := by
    intro z hz
    rw [hrnew_z, Option.some.injEq] at hz; subst hz
    have hwl : (wire p.val).length = p.length := wire_length p.val
    have htake_len : ((wire p.val).take at_f.val).length = at_f.val := by rw [List.length_take, hwl]; omega
    have hinv_len : ((wire p.val).take (limit6 (wire p.val))).length = limit6 (wire p.val) := by
      rw [List.length_take, hwl]; omega
    have hpre_atf := v6_fixed_header_prefix (wire p.val) at_f.val h40_atf
    have hpre_inv := v6_fixed_header_prefix (wire p.val) (limit6 (wire p.val)) (by omega)
    have hhdr_src : source6 (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) =
        source6 (wire p.val) := by
      have h1 : ∀ j, 8 ≤ j → j < 24 →
          (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val)))[j]? =
            (wire p.val)[j]? := fun j hlo hhi => by
        rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega), List.getElem?_take_of_lt (by omega)]
      unfold source6 slice; apply List.ext_getElem
      · rw [List.length_take, List.length_drop, List.length_set, htake_len, List.length_take, List.length_drop, hwl]; omega
      · intro j hj1 hj2
        have hj16 : j < 16 := by simp [List.length_take, List.length_drop, List.length_set, htake_len] at hj1; omega
        have hg1 := List.getElem?_eq_getElem hj1; have hg2 := List.getElem?_eq_getElem hj2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hg1 hg2
        exact Option.some.inj (hg1.symm.trans ((h1 (8 + j) (by omega) (by omega)).trans hg2))
    have hhdr_dst : destination6 (((wire p.val).take at_f.val).set h.field.val (UInt8.ofNat (fragNext (wire p.val) at_f.val))) =
        destination6 (wire p.val) :=
      zero6of_destination host (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val
        (cast != .Unicast) h40_atf (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos
    have hinv_src : source6 ((wire p.val).take (limit6 (wire p.val))) = source6 (wire p.val) := by
      have h40l : 40 ≤ (wire p.val).length := by omega
      rw [source6_eq _ (by omega), source6_eq _ h40l, hpre_inv.source]
    have hinv_dst : destination6 ((wire p.val).take (limit6 (wire p.val))) = destination6 (wire p.val) := by
      have h40l : 40 ≤ (wire p.val).length := by omega
      rw [destination6_eq _ (by omega), destination6_eq _ h40l, hpre_inv.destination]
    have headerAdmitted : Addressed6 host
        (zero6of host (wire p.val) (limit6 (wire p.val))
          at_f.val h.field.val (cast != .Unicast)).header := by
      dsimp only [zero6of]
      unfold Addressed6 at haddr ⊢
      rw [hhdr_src, hhdr_dst]
      exact haddr
    have invokingAdmitted : Addressed6 host
        ((wire p.val).take (limit6 (wire p.val))) := by
      unfold Addressed6 at haddr ⊢
      rw [hinv_src, hinv_dst]
      exact haddr
    refine
      { head40 := by simp [zero6of, htake_len]; exact h40_atf
        fieldPos := by simp [zero6of, htake_len]; exact hfld_pos
        headerV6 := by
          dsimp only [zero6of]; unfold v6Version byteAt
          rw [List.getElem?_set_ne (by rcases hfld_pos with h6 | ⟨h40f, _⟩ <;> omega),
            List.getElem?_take_of_lt (by omega)]
          exact hv6_p
        headerSource := ⟨headerAdmitted.fields.src_not_multicast, headerAdmitted.fields.src_not_loopback⟩
        inv40 := by dsimp only [zero6of]; omega
        invV6 := by dsimp only [zero6of]; rw [hpre_inv.version]; exact hv6_p
        invDestination := addressed6_static_dst_props host
          ((wire p.val).take (limit6 (wire p.val))) (by rw [hinv_len]; omega) invokingAdmitted
        invInspect := by dsimp only [zero6of]; rw [hinv_insp, hinv_len]
        invFragExt := by dsimp only [zero6of]; exact hinv_fext
        invUpperShift := by
          dsimp only [zero6of]
          rw [hinv_insp, List.length_set, htake_len]
          exact hinv_shift }
  refine ⟨r5, ss5, bs4,
    { run := ?_
      wf := hwf5
      count := hcnt4.trans hcnt3
      data_max := hdm4.trans hdm3
      earliest := hearl4.trans hearl3
      holding := hhold4.trans hhold3
      slots_ok := hss5_ref
      memory_ok := hbs4
      slots_len := hss5_len.trans (hss4_len.trans hss3_len)
      memory_len := hbs4_len.trans hbs3_len
      slots_other := ?_
      slot_at := ?_
      memory_other := ?_
      slot_matches := ?_
      zero_stored := hzok_new
      zero_destination := ?_ }⟩
  · exact fun complete => v6_join_first reads heads fits first hss3 hsl3_idx hsl3_hd0 hs2 hkeep hmutS4 hidxMut4 hs5_f
      hs6_c complete
  · intro _ i hi hne
    simp only [hss5_val, List.getElem_set_ne (Ne.symm hne), hss4_val, hss3_set]
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    exact ⟨by rw [hg5]; exact hsl4_gath,
      by rw [hg5]; show sl4.deadline = _; rw [hsl4_fields],
      by rw [hg5]; show sl4.key = key; rw [hsl4_fields]; exact hkey0,
      by rw [hg5]; show sl4.turn = _; rw [hsl4_fields]⟩
  · intro j hjne pos hp1 hp2
    exact (hbs4_ot j hjne pos (by rw [hdm3]; exact hp1) (by rw [hdm3]; exact hp2)).trans (hbs3_ot j hjne pos hp1 hp2)
  · intro h5
    have hg5 : ss5.val[atIdx.val]'h5 = sl5 := by simp only [hss5_val, List.getElem_set_self]
    rw [hg5]; exact hmatch5_sl5
  · intro z stored
    rw [hrnew_z, Option.some.injEq] at stored
    subst z
    exact zero6of_destination host (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val
      (cast != .Unicast) h40_atf (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos


/-- Any other fragment leaves the slot matching the reassembly with it. -/
theorem v6_gather_nonfirst_slot_match (tables : HostConfig)
    (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (atIdx startU endU newTot newReach : Usize)
    (ecn' : U8) (key : reasm.Key) (k : FictionetSpec.Ip.Host.Key)
    (q_base r_new : FictionetSpec.Ip.Host.Reassembly) (g : Fragment)
    (ss0 ss3 : Slice reasm.Slot) (bs0 bs3 : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hvl0 : atIdx.val < ss0.val.length) (hvl3 : atIdx.val < ss3.val.length)
    (hblen0 : r0.count.val * slotBytesNat r0.data_max.val + slotBytesNat r0.data_max.val ≤ bs0.length)
    (hbs3_len : bs3.length = bs0.length)
    (hdm_al : r0.data_max.val % 8 = 0)
    (hkv6 : key.version = .V6)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hmatch0 : SlotMatches tables r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) k q_base)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hnov : ¬ ∃ h0 ∈ q_base.fragments, Overlap g h0)
    (hg_start : g.start = startU.val) (hg_finish : g.finish = endU.val)
    (hstart_lt_end : startU.val < endU.val)
    (hrnew_frags : r_new.fragments = q_base.fragments ++ [g])
    (hrnew_first : r_new.first = q_base.first)
    (hrnew_deadline : r_new.deadline = q_base.deadline)
    (hrnew_ab : r_new.abandoned = q_base.abandoned)
    (hrnew_z : r_new.zero = q_base.zero) (unheaded : q_base.zero = none → g.start ≠ 0)
    (hsl3_eq : ss3.val[atIdx.val]'hvl3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach })
    (hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
      bs3.val[pos]? = bs0.val[pos]?)
    (hbs3_dt : ∀ pos < r0.data_max.val,
      bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
        if startU.val ≤ pos ∧ pos < endU.val then (bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
        else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]?)
    (htot1 : (newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val))
    (hreach_new : newReach.val = r_new.reach)
    (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
      (f.more = false → r_new.last = some f.finish))
    (hlw_new : ∀ (x : Nat), r_new.last = some x → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = x)
    (hblks_new : ∀ b < r0.data_max.val / 8,
      bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
        ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (hdat_new : HoldsFirst bs3 (slotBase r0.data_max.val atIdx.val + 128) r_new.fragments)
    (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn'_nmix : (ecn'.val &&& 9) ≠ 9) :
    SlotMatches tables r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new := by
  have hG0 := hmatch0.gathering hgath0
  have hzero0 := hG0.zero_kept
  rw [hsl3_eq]
  refine hmatch0.frame [.slot .total, .slot .ecn, .slot .reach, .entry .fragments, .entry .last,
    .bytes] (by reasm_same [hrnew_first, hrnew_deadline, hrnew_ab, hrnew_z]) ?_
  reasm_rest
  case lastWitness => exact fun _ => hlw_new
  case gathering =>
    intro _
    refine hG0.frame [.slot .total, .slot .ecn, .slot .reach, .entry .fragments, .entry .last,
      .bytes] (by reasm_same [hrnew_first, hrnew_deadline, hrnew_ab, hrnew_z]) ?_
    reasm_rest
    case totalLast => exact htot1
    case reachEq => exact hreach_new
    case fragmentsOk => exact hfrags_new
    case blocksMarked => exact hblks_new
    case dataHeld => exact hdat_new
    case ecnEq => exact hecn'_fold
    case ecnNoMix => exact hecn'_nmix
    case headless =>
      intro none_ f mem
      rw [hrnew_z] at none_
      rcases List.mem_append.mp (hrnew_frags ▸ mem) with old | new
      · exact hG0.headless none_ f old
      · rw [List.mem_singleton.mp new]; exact unheaded none_
    case zeroKept =>
      intro z hz
      rw [hrnew_z] at hz
      obtain ⟨hpos, hle128, hlg, hv6m⟩ := hzero0 z hz
      refine ⟨hpos, hle128, hlg, ?_⟩
      rw [hkey0, hkv6] at hv6m ⊢
      obtain ⟨hzle, hnx, hfl, hzh, hinv_z, hecn_f, ⟨f0, hf0_m, hf0_s, hf0_f, hf0_more⟩⟩ := hv6m
      have hhead_same : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
          slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
        unfold slotHeadBytes
        have hsb : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
          have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) (Nat.le_of_add_right_le hblen0)
          unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul] at hsb0
          simp only [Slice.length] at hsb0; omega
        have hsb3 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs3.val.length := by
          simp only [Slice.length] at hbs3_len; omega
        apply List.ext_getElem
        · simp only [List.slice_length, hbs3_len]
        · intro j hj1 hj2
          have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by
            rw [List.slice_length] at hj1
            have : min (slotBase r0.data_max.val atIdx.val + 128) bs3.val.length =
                slotBase r0.data_max.val atIdx.val + 128 := Nat.min_eq_left hsb3
            omega
          have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
            (slotBase r0.data_max.val atIdx.val + 128) j bs3.val ⟨hsb3, by omega⟩
          have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
            (slotBase r0.data_max.val atIdx.val + 128) j bs0.val ⟨hsb, by omega⟩
          have h3 := hbs3_hd (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j) (by omega) (by omega)
          rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
          exact Option.some.inj (h1.trans (h3.trans h2.symm))
      have hzero_le_start : (ss0.val[atIdx.val]'hvl0).zero.val ≤ startU.val := by
        by_contra hlt
        have hf0_pos : f0.start < f0.finish := hqbase_pos f0 hf0_m
        exact hnov ⟨f0, hf0_m, Or.inl ⟨by rw [hg_start, hg_finish]; exact hstart_lt_end, hf0_pos,
          by rw [hg_start, hf0_f]; omega, by rw [hf0_s, hg_finish]; omega⟩⟩
      have hdata_same : slotDataBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).zero.val =
          slotDataBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).zero.val := by
        unfold slotDataBytes
        have hsb : slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val ≤ bs0.val.length := by
          have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) (Nat.le_of_add_right_le hblen0)
          have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; omega
          unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul, hceil] at hsb0; rw [hceil]
          simp only [Slice.length] at hsb0; omega
        have hsb3 : slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val ≤ bs3.val.length := by
          simp only [Slice.length] at hbs3_len; omega
        apply List.ext_getElem
        · simp only [List.slice_length, hbs3_len]
        · intro j hj1 hj2
          have hj_lt : j < (ss0.val[atIdx.val]'hvl0).zero.val := by
            rw [List.slice_length] at hj1
            have : min (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) bs3.val.length =
                slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val := Nat.min_eq_left hsb3
            omega
          have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
            (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) j bs3.val ⟨hsb3, by omega⟩
          have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128)
            (slotBase r0.data_max.val atIdx.val + 128 + (ss0.val[atIdx.val]'hvl0).zero.val) j bs0.val ⟨hsb, by omega⟩
          have h3 := hbs3_dt j (by omega)
          have hnot_in : ¬ (startU.val ≤ j ∧ j < endU.val) := by omega
          simp only [hnot_in, ↓reduceIte] at h3
          rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
          exact Option.some.inj (h1.trans (h3.trans h2.symm))
      refine ⟨hzle, hnx, hfl, by rw [hhead_same]; exact hzh, by rw [hhead_same, hdata_same]; exact hinv_z,
        by rw [hrnew_frags, List.map_append, List.mem_append]; exact Or.inl hecn_f,
        ⟨f0, by rw [hrnew_frags]; exact List.mem_append_left _ hf0_m, hf0_s, hf0_f, hf0_more⟩⟩

end IpLayerV6
