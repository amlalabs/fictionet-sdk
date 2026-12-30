import CoreProofs.Lemmas.Loop.Admissible
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Reassemble.HoldsFirst

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `all_marked_spec`, `slotMatches_of_mem_eq`, `reasm_new_spec`, `reasm_slot_spec`, `reasm_expired_spec`, and more. The invariants are in `Inv/Reasm.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem all_marked_tail_loop_spec (blocks : Slice U8)
    (h01 : ∀ j < blocks.length, blocks.val[j]? = some 0#u8 ∨ blocks.val[j]? = some 1#u8) :
    ∀ (n : Nat) (k : Usize), blocks.length - k.val ≤ n →
      ∃ b, reasm.all_marked_tail_loop blocks k = ok b ∧
        (b = true ↔ ∀ j, k.val ≤ j → j < blocks.length → blocks.val[j]? = some 1#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [reasm.all_marked_tail_loop]
    have hge : ¬ (k < Slice.len blocks) := by
      show ¬ (k.val < blocks.length); omega
    refine ⟨true, by simp only [hge, ↓reduceIte], ?_⟩
    simp only [true_iff]
    intro j h1 h2; omega
  | succ n ih =>
    intro k hk
    rw [reasm.all_marked_tail_loop]
    by_cases hlt : k < Slice.len blocks
    · have hklt : k.val < blocks.length := by scalar_tac
      have hklt' : k.val < blocks.val.length := by simpa [Slice.length] using hklt
      obtain ⟨v, hv, hveq⟩ := slice_index_ok blocks k hklt
      simp only [hlt, ↓reduceIte, hv, bind_ok]
      by_cases hvz : v = 0#u8
      · refine ⟨false, by simp only [hvz, ↓reduceIte], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have h1 := hall k.val (le_refl _) hklt
        rw [List.getElem?_eq_getElem hklt', ← hveq, hvz] at h1
        exact absurd (Option.some.inj h1) u8_zero_ne_one
      · have hv1 : blocks.val[k.val]? = some 1#u8 := by
          rcases h01 k.val hklt with h0 | h1
          · rw [List.getElem?_eq_getElem hklt', ← hveq] at h0
            exact absurd (Option.some.inj h0) hvz
          · exact h1
        have hlen_le : blocks.length ≤ Usize.max := blocks.property
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨b, hb, hbiff⟩ := ih k1 (by rw [hk1v]; omega)
        refine ⟨b, by simp only [hvz, ↓reduceIte, hk1, bind_ok, hb], ?_⟩
        rw [hbiff, hk1v]
        constructor
        · intro hall j hj1 hj2
          by_cases hjk : j = k.val
          · subst hjk; exact hv1
          · exact hall j (by omega) hj2
        · intro hall j hj1 hj2
          exact hall j (by omega) hj2
    · have hge : blocks.length ≤ k.val := by scalar_tac
      refine ⟨true, by simp only [hlt, ↓reduceIte], ?_⟩
      simp only [true_iff]
      intro j h1 h2; omega

private theorem all_marked_loop_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max)
    (h01 : ∀ j < blocks.length, blocks.val[j]? = some 0#u8 ∨ blocks.val[j]? = some 1#u8) :
    ∀ (n : Nat) (k : Usize), k.val ≤ blocks.length → blocks.length - k.val ≤ n →
      ∃ b, reasm.all_marked_loop blocks k = ok b ∧
        (b = true ↔ ∀ j, k.val ≤ j → j < blocks.length → blocks.val[j]? = some 1#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk_sub
    rw [reasm.all_marked_loop]
    obtain ⟨i, hi, hiv⟩ := usize_add8_ok k (by omega)
    have hnotle : ¬ (i <= Slice.len blocks) := by
      show ¬ (i.val ≤ blocks.length); omega
    obtain ⟨b, hb, hbiff⟩ := all_marked_tail_loop_spec blocks h01 (blocks.length - k.val) k (le_refl _)
    refine ⟨b, ?_, hbiff⟩
    simp only [hi, bind_ok, hnotle, ↓reduceIte, reasm.all_marked_tail, hb]
  | succ n ih =>
    intro k hk_le hk_sub
    rw [reasm.all_marked_loop]
    obtain ⟨i, hi, hiv⟩ := usize_add8_ok k (by omega)
    by_cases hle : i <= Slice.len blocks
    · have h8 : k.val + 8 ≤ blocks.length := by
        have : i.val ≤ blocks.length := by scalar_tac
        omega
      have hl_max : blocks.length ≤ Usize.max := blocks.property
      obtain ⟨b0, hb0, hb0v⟩ := slice_index_ok blocks k (by omega)
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
      obtain ⟨b1, hb1, hb1v⟩ := slice_index_ok blocks k1 (by rw [hk1v]; omega)
      obtain ⟨k2, hk2, hk2v⟩ := usize_add2_ok k (by omega)
      obtain ⟨b2, hb2, hb2v⟩ := slice_index_ok blocks k2 (by rw [hk2v]; omega)
      obtain ⟨k3, hk3, hk3v⟩ := usize_add3_ok k (by omega)
      obtain ⟨b3, hb3, hb3v⟩ := slice_index_ok blocks k3 (by rw [hk3v]; omega)
      obtain ⟨k4, hk4, hk4v⟩ := usize_add4_ok k (by omega)
      obtain ⟨b4, hb4, hb4v⟩ := slice_index_ok blocks k4 (by rw [hk4v]; omega)
      obtain ⟨k5, hk5, hk5v⟩ := usize_add5_ok k (by omega)
      obtain ⟨b5, hb5, hb5v⟩ := slice_index_ok blocks k5 (by rw [hk5v]; omega)
      obtain ⟨k6, hk6, hk6v⟩ := usize_add6_ok k (by omega)
      obtain ⟨b6, hb6, hb6v⟩ := slice_index_ok blocks k6 (by rw [hk6v]; omega)
      obtain ⟨k7, hk7, hk7v⟩ := usize_add7_ok k (by omega)
      obtain ⟨b7, hb7, hb7v⟩ := slice_index_ok blocks k7 (by rw [hk7v]; omega)
      let word := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
      have hbody : (do
          let i2 ← Slice.index_usize blocks k
          let i3 ← k + 1#usize
          let i4 ← Slice.index_usize blocks i3
          let i5 ← k + 2#usize
          let i6 ← Slice.index_usize blocks i5
          let i7 ← k + 3#usize
          let i8 ← Slice.index_usize blocks i7
          let i9 ← k + 4#usize
          let i10 ← Slice.index_usize blocks i9
          let i11 ← k + 5#usize
          let i12 ← Slice.index_usize blocks i11
          let i13 ← k + 6#usize
          let i14 ← Slice.index_usize blocks i13
          let i15 ← k + 7#usize
          let i16 ← Slice.index_usize blocks i15
          let w ← lift (core.num.U64.from_le_bytes (Array.make 8#usize [i2, i4, i6, i8, i10, i12, i14, i16]))
          if w != 72340172838076673#u64 then ok false else reasm.all_marked_loop blocks i) =
          (if word != 72340172838076673#u64 then ok false else reasm.all_marked_loop blocks i) := by
        simp only [hb0, hk1, hb1, hk2, hb2, hk3, hb3, hk4, hb4, hk5, hb5, hk6, hb6, hk7, hb7,
          lift, bind_ok, word]
      simp only [hi, bind_ok, hle, ↓reduceIte]
      rw [hbody]
      by_cases hw1 : word = 72340172838076673#u64
      · have hne_f : (word != 72340172838076673#u64) = false := bne_eq_false_iff_eq.mpr hw1
        have ho := (u64_from_le_bytes_eq_ones_iff b0 b1 b2 b3 b4 b5 b6 b7).mp hw1
        obtain ⟨b, hb, hbiff⟩ := ih i (by rw [hiv]; omega) (by rw [hiv]; omega)
        refine ⟨b, by simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hb], ?_⟩
        rw [hbiff, hiv]
        constructor
        · intro hall j hj1 hj2
          by_cases hge8 : k.val + 8 ≤ j
          · exact hall j hge8 hj2
          · have hjl : j < blocks.val.length := by simpa [Slice.length] using hj2
            rw [List.getElem?_eq_getElem hjl]
            have hoff : j = k.val ∨ j = k.val + 1 ∨ j = k.val + 2 ∨ j = k.val + 3 ∨
                j = k.val + 4 ∨ j = k.val + 5 ∨ j = k.val + 6 ∨ j = k.val + 7 := by omega
            rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [← hb0v, ho.byte0]
            · congr 1; rw [← ho.byte1, hb1v]; congr 1; exact hk1v.symm
            · congr 1; rw [← ho.byte2, hb2v]; congr 1; exact hk2v.symm
            · congr 1; rw [← ho.byte3, hb3v]; congr 1; exact hk3v.symm
            · congr 1; rw [← ho.byte4, hb4v]; congr 1; exact hk4v.symm
            · congr 1; rw [← ho.byte5, hb5v]; congr 1; exact hk5v.symm
            · congr 1; rw [← ho.byte6, hb6v]; congr 1; exact hk6v.symm
            · congr 1; rw [← ho.byte7, hb7v]; congr 1; exact hk7v.symm
        · intro hall j hj1 hj2
          exact hall j (by omega) hj2
      · have hne_t : (word != 72340172838076673#u64) = true := bne_iff_ne.mpr hw1
        refine ⟨false, by simp only [hne_t, ↓reduceIte], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        apply hw1
        rw [u64_from_le_bytes_eq_ones_iff]
        have hat : ∀ m (hm : m < 8), blocks.val[k.val + m]'(by simp only [Slice.length] at h8; omega) = 1#u8 := by
          intro m hm
          have h1 := hall (k.val + m) (by omega) (by omega)
          rw [List.getElem?_eq_getElem (by simp only [Slice.length] at h8; omega)] at h1
          exact Option.some.inj h1
        exact { byte0 := (by rw [hb0v]; exact hat 0 (by omega))
                byte1 := (by rw [hb1v]; exact Eq.trans (by congr 1) (hat 1 (by omega)))
                byte2 := (by rw [hb2v]; exact Eq.trans (by congr 1) (hat 2 (by omega)))
                byte3 := (by rw [hb3v]; exact Eq.trans (by congr 1) (hat 3 (by omega)))
                byte4 := (by rw [hb4v]; exact Eq.trans (by congr 1) (hat 4 (by omega)))
                byte5 := (by rw [hb5v]; exact Eq.trans (by congr 1) (hat 5 (by omega)))
                byte6 := (by rw [hb6v]; exact Eq.trans (by congr 1) (hat 6 (by omega)))
                byte7 := (by rw [hb7v]; exact Eq.trans (by congr 1) (hat 7 (by omega))) }
    · obtain ⟨b, hb, hbiff⟩ := all_marked_tail_loop_spec blocks h01 (blocks.length - k.val) k (le_refl _)
      refine ⟨b, ?_, hbiff⟩
      simp only [hi, bind_ok, hle, ↓reduceIte, reasm.all_marked_tail, hb]

theorem all_marked_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max)
    (h01 : ∀ j < blocks.length, blocks.val[j]? = some 0#u8 ∨ blocks.val[j]? = some 1#u8) :
    ∃ b, reasm.all_marked blocks = ok b ∧
      (b = true ↔ ∀ j < blocks.length, blocks.val[j]? = some 1#u8) := by
  obtain ⟨b, hb, hbiff⟩ := all_marked_loop_spec blocks hroom h01 blocks.length 0#usize
    (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨b, hb, ?_⟩
  rw [hbiff]
  constructor
  · intro h j hj; exact h j (Nat.zero_le _) hj
  · intro h j _ hj; exact h j hj

/-! ### Frame preservation helpers for memory updates -/

theorem slotMatches_of_mem_eq {cfg : HostConfig} {dataMax : Nat} {bs bs' : Slice U8}
    {i : Nat} {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (halign : dataMax % 8 = 0)
    (hlen : slotBase dataMax (i + 1) ≤ bs.val.length)
    (hlen' : bs'.val.length = bs.val.length)
    (heq : ∀ p, slotBase dataMax i ≤ p → p < slotBase dataMax (i + 1) → bs'.val[p]? = bs.val[p]?)
    (hm : SlotMatches cfg dataMax bs i sl k q) :
    SlotMatches cfg dataMax bs' i sl k q := by
  have hblk : ∀ b < dataMax / 8,
      bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]? := by
    intro b hb
    apply heq
    · unfold slotBlocksOff; omega
    · unfold slotBlocksOff slotBase slotBytesNat ceilDiv8
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hdata : ∀ pos < dataMax,
      bs'.val[slotBase dataMax i + 128 + pos]? = bs.val[slotBase dataMax i + 128 + pos]? := by
    intro pos hp
    apply heq
    · omega
    · unfold slotBase slotBytesNat ceilDiv8
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hhead_eq : ∀ hd ≤ 128, slotHeadBytes bs' dataMax i hd = slotHeadBytes bs dataMax i hd := by
    intro hd hhd
    unfold slotHeadBytes
    have hsb_le : slotBase dataMax i + 128 ≤ bs.val.length := by
      unfold slotBase slotBytesNat ceilDiv8 at hlen ⊢
      rw [Nat.add_mul, Nat.one_mul] at hlen; omega
    apply List.ext_getElem
    · simp only [List.slice_length, hlen']
    · intro idx h1 h2
      have hidx : idx < hd := by rw [List.slice_length] at h1; omega
      have h1' : (bs'.val.slice (slotBase dataMax i + 128 - hd) (slotBase dataMax i + 128))[idx]? =
          (bs.val.slice (slotBase dataMax i + 128 - hd) (slotBase dataMax i + 128))[idx]? := by
        rw [List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
            List.getElem?_slice _ _ _ _ ⟨hsb_le, by omega⟩]
        apply heq
        · omega
        · unfold slotBase slotBytesNat ceilDiv8
          rw [Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h1'
      exact Option.some.inj h1'
  have hdata_slice_eq : ∀ ln ≤ dataMax, slotDataBytes bs' dataMax i ln = slotDataBytes bs dataMax i ln := by
    intro ln hln
    unfold slotDataBytes
    have hsb_le : slotBase dataMax i + 128 + ln ≤ bs.val.length := by
      unfold slotBase slotBytesNat ceilDiv8 at hlen ⊢
      rw [Nat.add_mul, Nat.one_mul] at hlen; omega
    apply List.ext_getElem
    · simp only [List.slice_length, hlen']
    · intro idx h1 h2
      have hidx : idx < ln := by rw [List.slice_length] at h1; omega
      have h1' : (bs'.val.slice (slotBase dataMax i + 128) (slotBase dataMax i + 128 + ln))[idx]? =
          (bs.val.slice (slotBase dataMax i + 128) (slotBase dataMax i + 128 + ln))[idx]? := by
        rw [List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
            List.getElem?_slice _ _ _ _ ⟨hsb_le, by omega⟩]
        exact hdata idx (by omega)
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h1'
      exact Option.some.inj h1'
  refine { hm with gathering := fun hg => ?_ }
  have hG := hm.gathering hg
  refine { hG with blocks_marked := ?_, data_held := ?_, zero_kept := ?_ }
  · intro b hb; rw [hblk b hb]; exact hG.blocks_marked b hb
  · exact hG.data_held.same (fun f hf => (hG.fragments_ok f hf).2.2.1) hdata
  · intro z hz
    obtain ⟨hpos, hle128, hlg, hhdr⟩ := hG.zero_kept z hz
    refine ⟨hpos, hle128, hlg, ?_⟩
    cases hv : sl.key.version with
    | V4 =>
      rw [hv] at hhdr; dsimp only at hhdr ⊢
      rw [hhead_eq sl.head.val hle128]; exact hhdr
    | V6 =>
      rw [hv] at hhdr; dsimp only at hhdr ⊢
      rw [hhead_eq sl.head.val hle128, hdata_slice_eq sl.zero.val hhdr.1]; exact hhdr

theorem setSlice_preserves_other_slot {bs : Slice U8} {dataMax idx j off : Nat} {patch : List U8}
    (hne : j ≠ idx)
    (hlo : slotBase dataMax idx ≤ off)
    (hhi : off + patch.length ≤ slotBase dataMax (idx + 1)) :
    ∀ p, slotBase dataMax j ≤ p → p < slotBase dataMax (j + 1) →
      (bs.setSlice! off patch).val[p]? = bs.val[p]? := by
  intro p hp1 hp2
  rw [Slice.setSlice!_val]
  apply List.setSlice!_getElem?_same
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have : slotBase dataMax (j + 1) ≤ slotBase dataMax idx :=
      Nat.mul_le_mul_right _ hlt
    omega
  · right
    have : slotBase dataMax (idx + 1) ≤ slotBase dataMax j :=
      Nat.mul_le_mul_right _ hgt
    omega

/-! ### `new` -/

/-- What `reasm.Reassembly.new_loop` leaves: octets `octets'` read as `bs'`, as long as `bs`, with every
slot's block map clear. -/
structure NewLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (count data_max k : Usize) (octets : Re) (bs : Slice U8) (octets' : Re) (bs' : Slice U8) : Prop where
  ok_eq : reasm.Reassembly.new_loop mem count data_max octets k = ok octets'
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets' = ok bs'
  memory_len : bs'.length = bs.length
  blocks_clean : ∀ j < count.val, ∀ b < data_max.val / 8,
      bs'.val[slotBlocksOff data_max.val j + b]? = some 0#u8

private theorem new_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaw : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (count data_max : Usize)
    (hdm : data_max.val ≤ 65536) (halign : data_max.val % 8 = 0) :
    ∀ (n : Nat) (k : Usize) (octets : Re) (bs : Slice U8),
      count.val - k.val ≤ n →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets = ok bs →
      count.val * slotBytesNat data_max.val ≤ bs.length →
      (∀ j < k.val, ∀ b < data_max.val / 8, bs.val[slotBlocksOff data_max.val j + b]? = some 0#u8) →
      ∃ octets' bs', NewLoopPost mem count data_max k octets bs octets' bs' := by
  intro n
  induction n with
  | zero =>
    intro k octets bs hsub href _ hprev
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨octets, bs,
      { ok_eq := by rw [reasm.Reassembly.new_loop]; simp only [hnotlt, ↓reduceIte]
        memory_ref := href
        memory_len := rfl
        blocks_clean := fun j hj => hprev j (by omega) }⟩
  | succ n ih =>
    intro k octets bs hsub href hlen hprev
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hsb_bound : (k.val + 1) * slotBytesNat data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hklt) hlen
      have hbs_max : bs.length ≤ Usize.max := bs.property
      have hceil_eq : ceilDiv8 data_max.val = data_max.val / 8 := by unfold ceilDiv8; omega
      have hmul_eq : (k.val + 1) * slotBytesNat data_max.val =
          slotBase data_max.val k.val + 128 + data_max.val + data_max.val / 8 := by
        unfold slotBase slotBytesNat
        rw [Nat.add_mul, Nat.one_mul, hceil_eq]; omega
      obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec data_max hdm
      obtain ⟨i3, hi3, hi3v⟩ := usize_mul_ok k sb (by rw [hsbv]; unfold slotBase at hmul_eq; omega)
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok i3 reasm.HEAD (by rw [hi3v, hsbv, head_val]; unfold slotBase at hmul_eq; omega)
      obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i4 data_max
        (by rw [hi4v, hi3v, hsbv, head_val]; unfold slotBase at hmul_eq; omega)
      obtain ⟨i5, hi5, hi5v⟩ := ceilDiv8_spec data_max
      obtain ⟨en, hen, henv⟩ := usize_add_ok blocks i5
        (by rw [hblocksv, hi4v, hi3v, hsbv, head_val, hi5v, hceil_eq]; unfold slotBase at hmul_eq; omega)
      obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hlaw octets bs href
      obtain ⟨s1, idxBack, hrange_post⟩ := slice_range_index_mut_ok bs blocks en
        (by rw [henv]; omega)
        (by rw [henv, hblocksv, hi4v, hi3v, hsbv, head_val, hi5v, hceil_eq]; unfold slotBase at hmul_eq; omega)
      have hidx := hrange_post.ok_eq
      have hs1l := hrange_post.len_eq
      have hidxBack := hrange_post.back_eq
      obtain ⟨s2, hfill, hs2l, hs2v⟩ := slice_fill_u8_ok s1 0#u8
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
      let bs1 := idxBack s2
      have hbs1_eq : bs1 = bs.setSlice! blocks.val s2.val := hidxBack s2
      have hbs1_len : bs1.length = bs.length := by
        simp only [Slice.length, hbs1_eq, Slice.setSlice!_val, List.length_setSlice!]
      have hbs1_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs1) = ok bs1 :=
        hrefB bs1 hbs1_len
      have hblocksv' : blocks.val = slotBlocksOff data_max.val k.val := by
        unfold slotBlocksOff slotBase; rw [hblocksv, hi4v, hi3v, hsbv, head_val]
      have hs2_vlen : s2.val.length = data_max.val / 8 := by
        show s2.length = data_max.val / 8
        rw [hs2l, hs1l, henv, hi5v, hceil_eq]; omega
      have hprev1 : ∀ j < k1.val, ∀ b < data_max.val / 8,
          bs1.val[slotBlocksOff data_max.val j + b]? = some 0#u8 := by
        intro j hj b hb
        rw [hbs1_eq, Slice.setSlice!_val]
        by_cases hjk : j = k.val
        · subst hjk
          have hmid : blocks.val ≤ slotBlocksOff data_max.val k.val + b ∧
              slotBlocksOff data_max.val k.val + b - blocks.val < s2.val.length ∧
              slotBlocksOff data_max.val k.val + b < bs.val.length := by
            simp only [Slice.length] at hsb_bound
            rw [hblocksv', hs2_vlen]
            unfold slotBlocksOff; omega
          rw [List.setSlice!_getElem?_middle bs.val s2.val blocks.val _ hmid, hs2v,
              List.getElem?_replicate]
          have : slotBlocksOff data_max.val k.val + b - blocks.val < s1.length := by
            rw [hs1l, henv, hi5v, hceil_eq, hblocksv']; omega
          simp only [this, ↓reduceIte]
        · have hjlt : j < k.val := by rw [hk1v] at hj; omega
          rw [List.setSlice!_getElem?_prefix bs.val s2.val blocks.val _ (by
            rw [hblocksv']
            unfold slotBlocksOff slotBase
            have hle : (j + 1) * slotBytesNat data_max.val ≤ k.val * slotBytesNat data_max.val :=
              Nat.mul_le_mul_right _ hjlt
            unfold slotBytesNat at hle ⊢
            rw [Nat.add_mul, Nat.one_mul, hceil_eq] at hle
            rw [hceil_eq]
            omega)]
          exact hprev j hjlt b hb
      obtain ⟨octets', bs', hpost⟩ :=
        ih k1 (backB bs1) bs1 (by rw [hk1v]; omega) hbs1_ref (by rw [hbs1_len]; exact hlen) hprev1
      refine ⟨octets', bs', { hpost with ok_eq := ?_, memory_len := by rw [hpost.memory_len, hbs1_len] }⟩
      rw [reasm.Reassembly.new_loop]
      simp only [hlt, ↓reduceIte, hsb, hi3, hi4, hblocks, hi5, hen, hmutB, bind_ok]
      show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bs { start := blocks, «end» := en }) _) = _
      rw [hidx, bind_ok]
      show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s1 0#u8) _) = _
      rw [hfill, bind_ok, hk1, bind_ok]
      exact hpost.ok_eq
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨octets, bs,
        { ok_eq := by rw [reasm.Reassembly.new_loop]; simp only [hlt, ↓reduceIte]
          memory_ref := href
          memory_len := rfl
          blocks_clean := fun j hj => hprev j (by omega) }⟩

/-- What `reasm.Reassembly.new` returns: an empty reassembly `r` of `layout`'s size, holding no slot. -/
structure NewPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (octets : Re) (slots : Sl) (layout : memory.Layout)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.new mem octets slots layout = ok r
  inv : ReasmInv mem cfg r []
  count_eq : r.count = layout.slots
  data_max_eq : r.data_max = layout.data_max
  holding_eq : r.holding = layout.slots

private theorem init_slots_loop_spec (count : Usize) :
    ∀ (n : Nat) (s : Slice reasm.Slot) (j : Usize),
      count.val - j.val ≤ n → count.val ≤ s.length →
      (∀ i, i < j.val → ∀ (hl : i < s.val.length),
        s.val[i]'hl = { reasm.FREE with turn := (s.val[i]'hl).turn } ∧ (s.val[i]'hl).turn.val = i) →
      ∃ s', reasm.init_slots_loop s count j = ok s' ∧ s'.length = s.length ∧
        ∀ i, i < count.val → ∀ (hl : i < s'.val.length),
          s'.val[i]'hl = { reasm.FREE with turn := (s'.val[i]'hl).turn } ∧ (s'.val[i]'hl).turn.val = i := by
  intro n
  induction n with
  | zero =>
    intro s j hrem hle hprev
    rw [reasm.init_slots_loop]
    have hge : ¬ (j < count) := by scalar_tac
    simp only [hge, ↓reduceIte]
    exact ⟨s, rfl, rfl, fun i hi hl => hprev i (by omega) hl⟩
  | succ m ih =>
    intro s j hrem hle hprev
    rw [reasm.init_slots_loop]
    by_cases hlt : j < count
    · simp only [hlt, ↓reduceIte]
      have hj_lt : j.val < count.val := by scalar_tac
      have hj_sl : j.val < s.length := by omega
      let sl_j : reasm.Slot := { reasm.FREE with turn := j }
      obtain ⟨s1, hupd, hs1_eq⟩ := ok_of_spec (Slice.update_spec s j sl_j (by simp only [Slice.length] at hj_sl; omega))
      have hs1_val : s1.val = s.val.set j.val sl_j := by rw [hs1_eq, Slice.set_val_eq]
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨j1, hj1, hj1v⟩ := usize_add1_ok j (by omega)
      have hs1_len : s1.length = s.length := by
        simp only [Slice.length, hs1_val, List.length_set]
      obtain ⟨s', hs', hs'_len, hs'_at⟩ := ih s1 j1
        (by rw [hj1v]; omega) (by rw [hs1_len]; exact hle) (fun i hi hl => by
          have hget : s1.val[i]'hl = (s.val.set j.val sl_j)[i]'(by rw [← hs1_val]; exact hl) := by
            simp only [hs1_val]
          rw [hget]
          by_cases heq : i = j.val
          · subst heq
            rw [List.getElem_set_self]
            exact ⟨rfl, rfl⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hprev i (by rw [hj1v] at hi; omega) _)
      refine ⟨s', ?_, hs'_len.trans hs1_len, hs'_at⟩
      rw [hupd, bind_ok, hj1, bind_ok]
      exact hs'
    · simp only [hlt, ↓reduceIte]
      have hge : count.val ≤ j.val := by scalar_tac
      exact ⟨s, rfl, rfl, fun i hi hl => hprev i (by omega) hl⟩

private theorem init_slots_loop_free {count : Usize} :
    ∀ slots j slots', reasm.init_slots_loop slots count j = ok slots' → (∀ slot ∈ slots.val, slot.phase = .Free) →
      slots'.length = slots.length ∧ ∀ slot ∈ slots'.val, slot.phase = .Free := by
  apply reasm.init_slots_loop.fixpoint_induct count
    (motive := fun f => ∀ slots j slots', f slots j = ok slots' → (∀ slot ∈ slots.val, slot.phase = .Free) →
      slots'.length = slots.length ∧ ∀ slot ∈ slots'.val, slot.phase = .Free)
  · exact Loop.answers_admissible2 _
  · intro f ih slots j slots' ran free
    dsimp only at ran
    split at ran
    · obtain ⟨next, wrote, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      unfold Slice.update at wrote
      split at wrote
      · simp at wrote
      cases Library.ok_inj wrote
      obtain ⟨length, all⟩ := ih _ _ _ ran fun slot inside => by
        rw [Slice.from_val] at inside
        rcases List.mem_or_eq_of_mem_set inside with old | rfl
        · exact free slot old
        · unfold reasm.FREE; rfl
      exact ⟨length.trans (by simp [Slice.length]), all⟩
    · cases Library.ok_inj ran
      exact ⟨rfl, free⟩

/-- `init_slots` leaves every slot of the table free. -/
theorem init_slots_free {slots slots' : Slice reasm.Slot} {count : Usize}
    (ran : reasm.init_slots slots count = ok slots') :
    slots'.length = slots.length ∧ ∀ slot ∈ slots'.val, slot.phase = .Free := by
  unfold reasm.init_slots at ran
  obtain ⟨_, filled, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, fill, length, value⟩ := slice_fill_slot_ok slots reasm.FREE
  cases Library.ok_inj (fill.symm.trans filled)
  obtain ⟨same, free⟩ := init_slots_loop_free _ _ _ ran fun slot inside => by
    rw [value] at inside
    rw [List.eq_of_mem_replicate inside]
    unfold reasm.FREE
    rfl
  exact ⟨same.trans length, free⟩

/-- `reasm.Reassembly.new` establishes `ReasmInv mem cfg r []` for any `cfg : HostConfig`
and any valid layout (`data_max ≤ 65536`, `data_max % 8 = 0`, slices large enough). -/
theorem reasm_new_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : ReasmSliceLaws mem)
    (octets : Re) (slots : Sl) (layout : memory.Layout)
    (hdm : layout.data_max.val ≤ 65536) (halign : layout.data_max.val % 8 = 0)
    (hcnt_pos : 0 < layout.slots.val)
    (hs_cap : ∃ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots = ok ss0 ∧
      layout.slots.val ≤ ss0.length)
    (hb_cap : ∃ bs0, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets = ok bs0 ∧
      layout.slots.val * slotBytesNat layout.data_max.val + slotBytesNat layout.data_max.val ≤ bs0.length) :
    ∀ (cfg : HostConfig), ∃ r, NewPost mem cfg octets slots layout r := by
  intro cfg
  obtain ⟨ss0, hss0, hss0_len⟩ := hs_cap
  obtain ⟨bs0, hbs0, hbs0_len⟩ := hb_cap
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hlaws.1 slots ss0 hss0
  obtain ⟨s0, hfillS, hs0_len, _⟩ := slice_fill_slot_ok ss0 reasm.FREE
  obtain ⟨s1, hinitS, hs1_len0, hs1_at⟩ := init_slots_loop_spec layout.slots layout.slots.val s0 0#usize
    (by simp) (by rw [hs0_len]; exact hss0_len) (fun _ hi => by simp at hi)
  have hs1_len : s1.length = ss0.length := hs1_len0.trans hs0_len
  have hs1_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS s1) = ok s1 :=
    hrefS s1 hs1_len
  obtain ⟨octets', bs', hloop⟩ :=
    new_loop_spec mem hlaws.2 layout.slots layout.data_max hdm halign layout.slots.val
      0#usize octets bs0 (Nat.sub_le _ _) hbs0 (Nat.le_of_add_right_le hbs0_len) (fun _ hj => by simp at hj)
  let r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { memory := octets'
      slots := backS s1
      count := layout.slots
      data_max := layout.data_max
      holding := layout.slots
      earliest := core.num.U64.MAX }
  have hfree_phase : reasm.FREE.phase = reasm.Phase.Free := by
    unfold reasm.FREE; rfl
  have hfree_reach : reasm.FREE.reach.val = 0 := by
    unfold reasm.FREE; rfl
  have hwf : ReasmWf mem r := by
    refine
      { laws := hlaws
        dataMaxBound := hdm
        dataMaxAligned := halign
        countPos := hcnt_pos
        holdingBound := le_refl _
        memSlices := ⟨s1, bs',
          { slots_ref := hs1_ref
            memory_ref := hloop.memory_ref
            count_le := by rw [hs1_len]; exact hss0_len
            memory_fit := by rw [hloop.memory_len]; exact hbs0_len
            slot_wf := ?_
            held_iff := ?_
            keys_distinct := ?_
            turns_valid := ?_ }⟩ }
    · intro i hi
      dsimp only [r] at hi
      have hfi := (hs1_at i hi (by show i < s1.length; omega)).1
      rw [hfi]
      exact
        { blocks01 := fun b hb => Or.inl (hloop.blocks_clean i hi b hb)
          freeClean := fun _ b hb => hloop.blocks_clean i hi b hb
          reachBound := by dsimp only; rw [hfree_reach]; exact Nat.zero_le _
          headBound := fun hne => absurd hfree_phase hne
          zeroBound := fun hne => absurd hfree_phase hne
          totalBound := fun hne => absurd hfree_phase hne
          tailClean := fun hne => absurd hfree_phase hne
          keyCanon := fun hne => absurd hfree_phase hne }
    · intro i hi
      dsimp only [r] at hi
      have hfi := (hs1_at i hi (by show i < s1.length; omega)).1
      rw [hfi]
      dsimp only
      rw [hfree_phase]
      constructor
      · intro h; cases h
      · intro h; change i = layout.slots.val at h; omega
    · intro i _ hi _ _ hact _
      dsimp only [r] at hi
      have hfi := (hs1_at i hi (by show i < s1.length; omega)).1
      rw [hfi] at hact
      dsimp only at hact
      rw [hfree_phase] at hact
      cases hact
    · refine ⟨fun i hi hl => ?_, fun i j hi hj hli hlj hne => ?_⟩
      · rw [(hs1_at i hi hl).2]; exact hi
      · intro heq
        have hv : (s1.val[i]'hli).turn.val = (s1.val[j]'hlj).turn.val := congrArg UScalar.val heq
        rw [(hs1_at i hi hli).2, (hs1_at j hj hlj).2] at hv
        exact hne hv
  refine ⟨r, { ok_eq := ?_, inv := ?_, count_eq := rfl, data_max_eq := rfl, holding_eq := rfl }⟩
  · unfold reasm.Reassembly.new
    rw [hmutS, bind_ok]
    show (Std.bind (reasm.init_slots ss0 layout.slots) _) = _
    have hinit : reasm.init_slots ss0 layout.slots = ok s1 := by
      unfold reasm.init_slots
      rw [hfillS, bind_ok]
      exact hinitS
    rw [hinit, bind_ok]
    dsimp only
    rw [hloop.ok_eq, bind_ok]
  · refine
      { wf := hwf
        pairwise := List.Pairwise.nil
        matchSlices := fun ss bs hss hbs => ?_
        turnOrder := fun _ _ => TurnsOrdered.nil _ _ }
    rw [hs1_ref, Result.ok.injEq] at hss; subst hss
    rw [hloop.memory_ref, Result.ok.injEq] at hbs; subst hbs
    refine ⟨?_, ?_, fun _ _ hmem => by cases hmem⟩
    · change core.num.U64.MAX.val = minWake (s1.val.take layout.slots.val) U64.max
      rw [u64_max_val]
      symm
      rw [minWake_eq_max_iff]
      intro sl hsl
      rw [List.mem_iff_getElem] at hsl
      obtain ⟨i, hi, rfl⟩ := hsl
      have hi_cnt : i < layout.slots.val := by rw [List.length_take] at hi; omega
      have hi_len : i < s1.val.length := by rw [List.length_take] at hi; omega
      rw [List.getElem_take, (hs1_at i hi_cnt hi_len).1]
      dsimp only
      rw [hfree_phase]
      rfl
    · intro i hi hilen hact
      rw [(hs1_at i hi hilen).1] at hact
      dsimp only at hact
      rw [hfree_phase] at hact
      cases hact

/-! ### `slot`, `expired`, and `wake` -/

theorem reasm_slot_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length),
        reasm.Reassembly.slot mem r idx = ok (ss.val[idx.val]'h) := by
  intro ss hss
  obtain ⟨ss0, _, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hcnt := hsl0.count_le
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hlt : idx.val < ss.length := by omega
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hlt
  refine ⟨by simpa [Slice.length] using hlt, ?_⟩
  unfold reasm.Reassembly.slot
  rw [hss, bind_ok, hsl, hslv]

theorem reasm_expired_wf_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize) (now : U64)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        let sl := ss.val[idx.val]'h
        reasm.Reassembly.expired mem r idx now = ok b ∧
        (b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val) := by
  intro ss hss
  obtain ⟨ss0, _, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hcnt := hsl0.count_le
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

/-- The entry `q` of an expired slot `sl` (slot `idx` of `bs`): it matches the slot and is past its timeout
at `now`, as is the reassembly's earliest deadline. -/
structure ExpiredEntry (cfg : HostConfig) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64) (bs : Slice U8) (sl : reasm.Slot)
    (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  mem : (keyOf sl.key, q) ∈ qr
  slot_matches : SlotMatches cfg r.data_max.val bs idx.val sl (keyOf sl.key) q
  past_timeout : q.deadline ≤ now.val
  earliest_le : r.earliest.val ≤ now.val

/-- What `reasm.Reassembly.expired` finds of slot `idx` (read as `sl`) at `now`: `b` says whether the
slot is active and past its timeout, and an expired slot matches its entry, which is past its timeout too. -/
structure ExpiredPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64) (ss : Slice reasm.Slot) (bs : Slice U8) (b : Bool) (sl : reasm.Slot) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  ok_eq : reasm.Reassembly.expired mem r idx now = ok b
  expired_iff : b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val
  on_expired : b = true → ∃ q, ExpiredEntry cfg r qr idx now bs sl q

/-- Slot `idx` of the slot slice `ss` (octets `bs`) and what `reasm.Reassembly.expired` finds of it. -/
structure ExpiredSlot
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64) (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  idx_lt : idx.val < ss.val.length
  found : ∃ (b : Bool), ExpiredPost mem cfg r qr idx now ss bs b (ss.val[idx.val]'idx_lt)

theorem reasm_expired_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8), ExpiredSlot mem cfg r qr idx now ss bs := by
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  obtain ⟨h, b, hexp, hbiff⟩ := reasm_expired_wf_spec mem r idx now hinv.wf hidx ss hss
  obtain ⟨hearl, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, { idx_lt := h, found := ⟨b,
    { slots_ref := hss, memory_ref := hbs, ok_eq := hexp, expired_iff := hbiff, on_expired := ?_ }⟩ }⟩
  intro hb
  obtain ⟨hact, hle⟩ := hbiff.mp hb
  obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hidx h hact
  have hdl := hm.deadlineEq
  have hto : q.deadline ≤ now.val := by
    rw [hm.timeoutEq, ← hm.firstEq]; exact hle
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
  exact ⟨q, { mem := hmem, slot_matches := hm, past_timeout := hto, earliest_le := hearl_le }⟩

end Engine

end IpLayerReassemble
