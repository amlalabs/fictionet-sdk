import IpLayer.Lemmas.Reassemble.OnePieceMore
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero

/-! # A reassembly with one more IPv6 fragment

`v6_gather_piece`: what the slot's octets, blocks, reach and end say of the fragments once the
octets of one more are in place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

/-- `r` is `q` with the fragment `g`, whose octets `data` the slot took from `start` to `finish`: the
slot's fields that `SlotGathering` ties to the fragments hold for `r`. -/
theorem v6_gather_piece {destined : List UInt8 → Bool} {dataMax i : Nat} {old new : Slice U8}
    {sl : reasm.Slot} {q r : FictionetSpec.Ip.Host.Reassembly} {g : Fragment} {data : Slice U8}
    {start finish newReach : Usize}
    (held : SlotGathering destined dataMax old i sl q)
    (witness : ∀ n, q.last = some n → ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n)
    (frags : r.fragments = q.fragments ++ [g])
    (last : r.last = if g.more then q.last else some g.finish)
    (aligned : Aligned g) (start8 : start.val % 8 = 0) (hg_start : g.start = start.val)
    (hg_finish : g.finish = finish.val) (hg_bytes : g.bytes = wire data.val) (hg_ecn : g.ecn < 4)
    (hend_eq : finish.val = start.val + data.length) (fits : finish.val ≤ dataMax)
    (ends : g.more = false → sl.total = reasm.UNKNOWN ∨ sl.total = finish)
    (reach : newReach.val = max sl.reach.val finish.val)
    (blocks : ∀ b < dataMax / 8, new.val[slotBlocksOff dataMax i + b]? =
      if start.val < finish.val ∧ start.val / 8 ≤ b ∧ b < ceilDiv8 finish.val then some 1#u8
      else old.val[slotBlocksOff dataMax i + b]?)
    (octets : ∀ pos < dataMax, new.val[slotBase dataMax i + 128 + pos]? =
      if start.val ≤ pos ∧ pos < finish.val then data.val[pos - start.val]?
      else old.val[slotBase dataMax i + 128 + pos]?) :
    (∀ f ∈ r.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → r.last = some f.finish)) ∧
    newReach.val = r.reach ∧
    (∀ n, r.last = some n → ∃ f ∈ r.fragments, f.more = false ∧ f.finish = n) ∧
    (∀ b < dataMax / 8, new.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
      ∃ f ∈ r.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish) ∧
    ∀ pos, (∃ f ∈ r.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ r.fragments, ∃ u : U8, new.val[slotBase dataMax i + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv) := by
  have fragments_ok : ∀ f ∈ r.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧
      f.ecn < 4 ∧ (f.more = false → r.last = some f.finish) := by
    intro f0 hf0
    simp only [frags, List.mem_append, List.mem_singleton] at hf0
    rcases hf0 with hm_o | rfl
    · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := held.fragments_ok f0 hm_o
      refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
      have hlo := hm0 hfm
      cases hgm : g.more with
      | true => simp [last, hgm, hlo]
      | false =>
        rcases held.total_last with ⟨_, hno⟩ | ⟨htne, hls⟩
        · rw [hlo] at hno; cases hno
        · rw [hlo] at hls
          rcases ends hgm with hu | heq_e
          · exact absurd hu htne
          · have hf_eq : f0.finish = finish.val := by have := Option.some.inj hls; rw [this, heq_e]
            simp [last, hgm, hg_finish, hf_eq]
    · exact ⟨aligned, by rw [hg_start]; exact start8, by rw [hg_finish]; exact fits, hg_ecn,
        fun hgm => by simp [last, hgm]⟩
  refine ⟨fragments_ok, ?_, ?_, ?_, ?_⟩
  · rw [reach, held.reach_eq, ← hg_finish]; unfold Reassembly.reach
    rw [frags, reach_append_singleton]
  · exact piece_last witness frags last
  · exact piece_blocks frags hg_start hg_finish held.blocks_marked blocks
  · rintro pos ⟨f0, hf0, hlo0, hhi0⟩
    have hpos_lt : pos < dataMax := by have := (fragments_ok f0 hf0).2.2.1; omega
    rw [octets pos hpos_lt]
    rw [frags] at hf0 ⊢
    by_cases hin : start.val ≤ pos ∧ pos < finish.val
    · simp only [hin.1, hin.2, and_self, ↓reduceIte]
      have hidx_d : pos - start.val < data.val.length := by show pos - start.val < data.length; omega
      refine ⟨g, List.mem_append_right _ List.mem_cons_self, data.val[pos - start.val]'hidx_d,
        List.getElem?_eq_getElem hidx_d, ?_⟩
      unfold Fragment.byteAt
      simp only [hg_start, hin.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map,
        List.getElem?_eq_getElem hidx_d, Option.map_some]
    · simp only [hin, ↓reduceIte]
      have hex_old : ∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish := by
        simp only [List.mem_append, List.mem_singleton] at hf0
        rcases hf0 with hmo | rfl
        · exact ⟨f0, hmo, hlo0, hhi0⟩
        · rw [hg_start] at hlo0; rw [hg_finish] at hhi0; exact absurd ⟨hlo0, hhi0⟩ hin
      obtain ⟨f', hf', u, hu, hfb⟩ := held.data_held pos hex_old
      exact ⟨f', List.mem_append_left _ hf', u, hu, hfb⟩

/-- The placement result reports overlap exactly when a stored fragment overlaps the arrival. -/
theorem v6_gather_place_overlap
    (dataMax start length : Nat) (dataMaxAligned : dataMax % 8 = 0)
    (fits : start + length ≤ dataMax) (nonempty : 0 < length)
    (q_base : Reassembly) (g : Fragment)
    (hg_start : g.start = start) (hg_finish : g.finish = start + length)
    (hg_aligned : g.start % 8 = 0)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hfrags0 : ∀ f ∈ q_base.fragments, Aligned f ∧ f.start % 8 = 0 ∧
      f.finish ≤ dataMax ∧ f.ecn < 4 ∧ (f.more = false → q_base.last = some f.finish))
    (marked : Nat → Prop)
    (hblks0 : ∀ b < dataMax / 8, marked b ↔
      ∃ f ∈ q_base.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (placed : reasm.Placed)
    (hov_iff : placed = .Overlap ↔
      reasm.Overlaps.Refused = reasm.Overlaps.Refused ∧ ∃ b, start / 8 ≤ b ∧
        b < ceilDiv8 (start + length) ∧ marked b) :
    placed = .Overlap ↔ ∃ f ∈ q_base.fragments, Overlap g f := by
  rw [hov_iff]
  constructor
  · rintro ⟨_, b, hb_lo, hb_hi, hb_one⟩
    have hb_dm : b < dataMax / 8 := by
      have hce : ceilDiv8 (start + length) ≤ dataMax / 8 := by
        unfold ceilDiv8; omega
      omega
    obtain ⟨h0, hh0, hh_pos, hh_lo, hh_hi⟩ := (hblks0 b hb_dm).mp hb_one
    have hh_s8 := (hfrags0 h0 hh0).2.1
    have h8b_g : 8 * b < g.finish := by rw [hg_finish]; unfold ceilDiv8 at hb_hi; omega
    have h8b_h : 8 * b < h0.finish := by unfold ceilDiv8 at hh_hi; omega
    exact ⟨h0, hh0, Or.inl ⟨by rw [hg_start, hg_finish]; omega, hh_pos, by rw [hg_start]; omega, by omega⟩⟩
  · rintro ⟨h0, hh0, hov0⟩
    have hh_pos : h0.start < h0.finish := hqbase_pos h0 hh0
    have hg_pos : g.start < g.finish := by rw [hg_start, hg_finish]; omega
    have hgl_hh : g.start < h0.finish ∧ h0.start < g.finish := by
      rcases hov0 with ⟨_, _, h1, h2⟩ | ⟨h0', _, _⟩ | ⟨h0', _, _⟩
      · exact ⟨h1, h2⟩
      · omega
      · omega
    let pos := max g.start h0.start
    have hgl : g.start ≤ pos := Nat.le_max_left _ _
    have hhl : h0.start ≤ pos := Nat.le_max_right _ _
    have hgh : pos < g.finish := by dsimp only [pos]; omega
    have hhh : pos < h0.finish := by dsimp only [pos]; omega
    refine ⟨rfl, pos / 8, by rw [← hg_start]; omega, by rw [← hg_finish]; unfold ceilDiv8; omega, ?_⟩
    have hb_dm : pos / 8 < dataMax / 8 := by
      have := (hfrags0 h0 hh0).2.2.1; omega
    exact (hblks0 (pos / 8) hb_dm).mpr ⟨h0, hh0, hh_pos, by omega, by unfold ceilDiv8; omega⟩

end IpLayerV6
