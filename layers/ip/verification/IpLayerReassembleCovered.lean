import IpLayerReassembleInv
import IpLayerReassemblePages
import IpLayerReassembleMarks

/-! # Reassembly: `covered` and `complete`

`covered` answers whether every block from `start / 8` up to `ceilDiv8 end` is
marked in the slot's pages; `complete`, whether the slot holds its headers,
its end, and every block up to it. Against the RFC host: a complete slot's
entry is `Finished` and its data reassembles the fragments. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

theorem reasm_covered_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx start end_ : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hend : end_.val ≤ r.data_max.val) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        reasm.Reassembly.covered mem r idx start end_ = ok b ∧
        (b = true ↔ (end_.val ≤ start.val ∨ ∀ blk, start.val / 8 ≤ blk → blk < ceilDiv8 end_.val →
          slotMark bs.val r.data_max.val (ss.val[idx.val]'h) blk = true)) := by
  -- NO RULING NEEDED (calls.md, 2026-12-03): proof work only; Fable found no native-vs-spec call here.
  sorry

theorem reasm_complete_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        let sl := ss.val[idx.val]'h
        reasm.Reassembly.complete mem r idx = ok b ∧
        (b = true ↔ sl.head.val ≠ 0 ∧ sl.total ≠ reasm.UNKNOWN ∧
          ∀ blk < ceilDiv8 sl.total.val, slotMark bs.val r.data_max.val sl blk = true) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hm⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  have hnf := hnotfree ss hss hidx_vl
  have hswf := hm.slots idx.val hidx
  obtain ⟨x, hx, hxv⟩ := slice_index_ok ss idx hidx_vl
  refine ⟨hidx_vl, ?_⟩
  unfold reasm.Reassembly.complete
  simp only [hss, bind_ok, hx]
  rw [← hxv]
  by_cases hh : x.head = 0#usize
  · have hh' : x.head.val = 0 := by rw [hh]; rfl
    refine ⟨false, by simp [hh], ?_⟩
    simp [hh']
  · have hh' : x.head.val ≠ 0 := fun e => hh (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases ht : x.total = reasm.UNKNOWN
    · refine ⟨false, by simp [hh, ht], ?_⟩
      simp [ht]
    · have htl : x.total.val ≤ r.data_max.val := by
        rcases hswf.totalBound hnf with h | h
        · rw [← hxv] at h; exact absurd h ht
        · rw [← hxv] at h; exact h.2
      obtain ⟨_, b, hcov, hb⟩ := reasm_covered_spec mem r idx 0#usize x.total hwf hidx htl ss bs hss hbs
      refine ⟨b, by simp only [hh, ht, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; exact hcov, ?_⟩
      rw [hb]
      have h0 : (0#usize).val = 0 := rfl
      rw [h0]
      constructor
      · intro hc
        refine ⟨hh', ht, fun blk hblk => ?_⟩
        rcases hc with hc | hc
        · unfold ceilDiv8 at hblk; omega
        · rw [hxv]; exact hc blk (Nat.zero_le _) hblk
      · rintro ⟨_, _, hc⟩
        exact Or.inr fun blk _ hblk => by rw [← hxv]; exact hc blk hblk

theorem slotData_getElem? {bs : List U8} {dm : Nat} {sl : reasm.Slot} {n pos : Nat} (h : pos < n) :
    (slotData bs dm sl n)[pos]? = some (slotByte bs dm sl pos) := by
  unfold slotData; simp [h]

theorem slotData_length (bs : List U8) (dm : Nat) (sl : reasm.Slot) (n : Nat) :
    (slotData bs dm sl n).length = n := by
  unfold slotData; simp

theorem reasm_complete_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs sl k q) (hg : sl.phase = .Gathering)
    (hhd : sl.head.val ≠ 0) (htot : sl.total ≠ reasm.UNKNOWN)
    (hall : ∀ blk < ceilDiv8 sl.total.val, slotMark bs.val dataMax sl blk = true) :
    ∃ z, Finished q sl.total.val z ∧
      Reassembles q.fragments sl.total.val (wire (slotData bs.val dataMax sl sl.total.val)) := by
  obtain ⟨htot_m, _, hfrags, hblks, hdat, _, _, hhd0, _⟩ := hm.gathering hg
  have hlast : q.last = some sl.total.val := by
    rcases htot_m with ⟨hu, _⟩ | ⟨_, hs⟩
    · exact absurd hu htot
    · exact hs
  have hzero_ex : ∃ z, q.zero = some z := by
    cases hz : q.zero with
    | none => exact absurd (hhd0.mpr hz) hhd
    | some z => exact ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := hzero_ex
  have hcov : ∀ pos < sl.total.val, ∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish := by
    intro pos hpos
    let blk := pos / 8
    have hblk_lt : blk < ceilDiv8 sl.total.val := by unfold ceilDiv8; dsimp only [blk]; omega
    obtain ⟨f, hf, _, hfb1, hfb2⟩ := (hblks blk).mp (hall blk hblk_lt)
    obtain ⟨hfal, hf8, _, _, hflast⟩ := hfrags f hf
    have hlo : f.start ≤ pos := by dsimp only [blk] at hfb1; omega
    have hhi : pos < f.finish := by
      cases hfm : f.more with
      | true =>
        have hlen8 : f.bytes.length % 8 = 0 := hfal hfm
        have hfin8 : f.finish % 8 = 0 := by unfold Fragment.finish; omega
        unfold ceilDiv8 at hfb2; dsimp only [blk] at hfb2; omega
      | false =>
        have hfeq := hflast hfm
        rw [hlast] at hfeq
        have : sl.total.val = f.finish := Option.some.inj hfeq
        omega
    exact ⟨f, hf, hlo, hhi⟩
  have hfin : Finished q sl.total.val z := ⟨hlast, ⟨sl.total.val, hlast, hcov⟩, hz⟩
  have hreasm : Reassembles q.fragments sl.total.val (wire (slotData bs.val dataMax sl sl.total.val)) := by
    refine ⟨?_, ?_⟩
    · rw [wire_length, slotData_length]
    · intro pos byte hget
      have hpos : pos < sl.total.val := by
        have hlt := List.getElem?_eq_some_iff.mp hget
        obtain ⟨h1, _⟩ := hlt
        rw [wire_length, slotData_length] at h1; exact h1
      obtain ⟨f, hf, hfb⟩ := hdat pos (hcov pos hpos)
      have hget_w : (wire (slotData bs.val dataMax sl sl.total.val))[pos]? =
          some (UInt8.ofBitVec (slotByte bs.val dataMax sl pos).bv) := by
        simp only [wire, List.getElem?_map, slotData_getElem? hpos, Option.map_some]
      rw [hget_w] at hget
      cases hget
      exact ⟨f, hf, hfb⟩
  exact ⟨z, hfin, hreasm⟩

/-- The converse of `reasm_complete_rfc`: when `complete` says no, the entry is not finished. -/
theorem reasm_incomplete_unfinished {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs sl k q) (hg : sl.phase = .Gathering)
    (hnot : ¬ (sl.head.val ≠ 0 ∧ sl.total ≠ reasm.UNKNOWN ∧
      ∀ blk < ceilDiv8 sl.total.val, slotMark bs.val dataMax sl blk = true)) :
    ¬ ∃ n z, Finished q n z := by
  rintro ⟨n, z, hlast, ⟨n', hlast', hcov⟩, hz⟩
  obtain ⟨htot_m, _, hfrags, hblks, hdat, _, _, hhd0, _⟩ := hm.gathering hg
  have hn' : n' = n := by rw [hlast] at hlast'; exact (Option.some.inj hlast').symm
  subst hn'
  have htot_ne : sl.total ≠ reasm.UNKNOWN := by
    rcases htot_m with ⟨_, hl⟩ | ⟨hne, _⟩
    · rw [hl] at hlast; cases hlast
    · exact hne
  have htot_val : sl.total.val = n' := by
    rcases htot_m with ⟨hu, _⟩ | ⟨_, hl⟩
    · exact absurd hu htot_ne
    · rw [hl] at hlast; exact Option.some.inj hlast
  have hhd : sl.head.val ≠ 0 := by
    intro h0
    have := hhd0.mp h0
    rw [hz] at this; cases this
  apply hnot
  refine ⟨hhd, htot_ne, fun blk hblk => ?_⟩
  unfold ceilDiv8 at hblk
  have hpos : blk * 8 < n' := by omega
  obtain ⟨f, hf, hlo, hhi⟩ := hcov (blk * 8) hpos
  exact (hblks blk).mpr ⟨f, hf, by omega, by omega, by unfold ceilDiv8; omega⟩

end IpLayerReassemble
