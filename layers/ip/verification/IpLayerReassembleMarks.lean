import IpLayerReassembleBase

/-! # Reassembly: `any_marked` and `all_marked` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble


theorem u64_from_le_bytes_inj (a b : Std.Array U8 8#usize) :
    core.num.U64.from_le_bytes a = core.num.U64.from_le_bytes b ↔ a.val = b.val := by
  constructor
  · intro heq
    have hbv : (core.num.U64.from_le_bytes a).bv = (core.num.U64.from_le_bytes b).bv :=
      congrArg UScalar.bv heq
    simp only [core.num.U64.from_le_bytes] at hbv
    have ha : a.val.length = 8 := by rw [a.property]; scalar_tac
    have hb : b.val.length = 8 := by rw [b.property]; scalar_tac
    apply List.ext_getElem (by omega)
    intro m hm1 hm2
    apply UScalar.eq_of_val_eq
    have hbv_eq : a.val[m].bv = b.val[m].bv := by
      apply BitVec.eq_of_getElem_eq
      intro k hk
      have hj : 8 * m + k < 64 := by omega
      have hbit := congrArg (fun v : BitVec 64 => v[8 * m + k]'hj) hbv
      have hma : 8 * m + k < 8 * (a.val.map U8.bv).length := by rw [List.length_map, ha]; omega
      have hmb : 8 * m + k < 8 * (b.val.map U8.bv).length := by rw [List.length_map, hb]; omega
      change (BitVec.cast (by simp [List.length_map, ha]) (BitVec.fromLEBytes (a.val.map U8.bv)))[8 * m + k]'hj =
        (BitVec.cast (by simp [List.length_map, hb]) (BitVec.fromLEBytes (b.val.map U8.bv)))[8 * m + k]'hj at hbit
      rw [BitVec.getElem_cast, BitVec.getElem_cast,
          BitVec.fromLEBytes_getElem (a.val.map U8.bv) (8 * m + k) hma,
          BitVec.fromLEBytes_getElem (b.val.map U8.bv) (8 * m + k) hmb] at hbit
      have hdiv : (8 * m + k) / 8 = m := by omega
      have hmod : (8 * m + k) % 8 = k := by omega
      have hidx_a : (a.val.map U8.bv)[(8 * m + k) / 8]'(by rw [List.length_map, ha]; omega) = (a.val[m]'hm1).bv := by
        rw [List.getElem_map]; congr 1; simp only [hdiv]
      have hidx_b : (b.val.map U8.bv)[(8 * m + k) / 8]'(by rw [List.length_map, hb]; omega) = (b.val[m]'hm2).bv := by
        rw [List.getElem_map]; congr 1; simp only [hdiv]
      rw [hidx_a, hidx_b, hmod] at hbit
      dsimp only [Byte.testBit] at hbit
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
      exact hbit
    exact congrArg BitVec.toNat hbv_eq
  · intro h
    rw [Aeneas.Std.Array.ext a b h]

theorem u64_zero_from_le_bytes :
    core.num.U64.from_le_bytes (Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) = 0#u64 := by
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hj64 : j < 64 := hj
  dsimp only [core.num.U64.from_le_bytes]
  rw [BitVec.getElem_cast]
  have hlst : (Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val.map U8.bv =
      [(0#u8).bv, (0#u8).bv, (0#u8).bv, (0#u8).bv, (0#u8).bv, (0#u8).bv, (0#u8).bv, (0#u8).bv] := rfl
  rw [BitVec.fromLEBytes_getElem _ j (by rw [hlst]; simp only [List.length_cons, List.length_nil]; omega)]
  let x := ((Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val.map U8.bv)[j / 8]'(by
      rw [hlst]; simp only [List.length_cons, List.length_nil]; omega)
  have h0 : x = (0#u8).bv := by
    have hmem : x ∈ (Array.make 8#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val.map U8.bv :=
      List.getElem_mem _
    rw [hlst] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem
    exact hmem
  change Byte.testBit x (j % 8) = _
  rw [h0]
  dsimp only [Byte.testBit]
  rw [BitVec.getElem_eq_testBit_toNat]
  have h8 : (0#u8).bv.toNat = 0 := by change (0#u8).val = 0; scalar_tac
  have h64 : (0#u64).bv.toNat = 0 := by change (0#u64).val = 0; scalar_tac
  rw [h8, h64]
  simp only [Nat.zero_testBit]

theorem u64_ones_from_le_bytes :
    core.num.U64.from_le_bytes (Array.make 8#usize [1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8]) =
      72340172838076673#u64 := by
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hj64 : j < 64 := hj
  dsimp only [core.num.U64.from_le_bytes]
  rw [BitVec.getElem_cast]
  have hlst : (Array.make 8#usize [1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8]).val.map U8.bv =
      [(1#u8).bv, (1#u8).bv, (1#u8).bv, (1#u8).bv, (1#u8).bv, (1#u8).bv, (1#u8).bv, (1#u8).bv] := rfl
  rw [BitVec.fromLEBytes_getElem _ j (by rw [hlst]; simp only [List.length_cons, List.length_nil]; omega)]
  let x := ((Array.make 8#usize [1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8]).val.map U8.bv)[j / 8]'(by
      rw [hlst]; simp only [List.length_cons, List.length_nil]; omega)
  have h1 : x = (1#u8).bv := by
    have hmem : x ∈ (Array.make 8#usize [1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8]).val.map U8.bv :=
      List.getElem_mem _
    rw [hlst] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem
    exact hmem
  change Byte.testBit x (j % 8) = _
  rw [h1]
  dsimp only [Byte.testBit]
  rw [BitVec.getElem_eq_testBit_toNat]
  have h8 : (1#u8).bv.toNat = 1 := by change (1#u8).val = 1; scalar_tac
  have h64 : (72340172838076673#u64).bv.toNat = 72340172838076673 := by
    change (72340172838076673#u64).val = 72340172838076673; scalar_tac
  rw [h8, h64]
  have hdec : ∀ k : Fin 64, (1 : Nat).testBit (k.val % 8) = (72340172838076673 : Nat).testBit k.val := by
    decide
  exact hdec ⟨j, hj64⟩

theorem u64_from_le_bytes_eq_zero_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) = 0#u64 ↔
      b0 = 0#u8 ∧ b1 = 0#u8 ∧ b2 = 0#u8 ∧ b3 = 0#u8 ∧
      b4 = 0#u8 ∧ b5 = 0#u8 ∧ b6 = 0#u8 ∧ b7 = 0#u8 := by
  rw [← u64_zero_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val, List.cons.injEq, and_true]

theorem u64_from_le_bytes_eq_ones_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) =
      72340172838076673#u64 ↔
      b0 = 1#u8 ∧ b1 = 1#u8 ∧ b2 = 1#u8 ∧ b3 = 1#u8 ∧
      b4 = 1#u8 ∧ b5 = 1#u8 ∧ b6 = 1#u8 ∧ b7 = 1#u8 := by
  rw [← u64_ones_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val, List.cons.injEq, and_true]

theorem any_marked_tail_loop_spec (blocks : Slice U8) :
    ∀ (n : Nat) (k : Usize), blocks.length - k.val ≤ n →
      ∃ b, reasm.any_marked_tail_loop blocks k = ok b ∧
        (b = true ↔ ∃ j, k.val ≤ j ∧ j < blocks.length ∧ blocks.val[j]? ≠ some 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [reasm.any_marked_tail_loop]
    have hge : ¬ (k < Slice.len blocks) := by
      show ¬ (k.val < blocks.length); omega
    refine ⟨false, by simp only [hge, ↓reduceIte], ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ n ih =>
    intro k hk
    rw [reasm.any_marked_tail_loop]
    by_cases hlt : k < Slice.len blocks
    · have hklt : k.val < blocks.length := by scalar_tac
      have hklt' : k.val < blocks.val.length := by simpa [Slice.length] using hklt
      obtain ⟨v, hv, hveq⟩ := slice_index_ok blocks k hklt
      simp only [hlt, ↓reduceIte, hv, bind_ok]
      by_cases hvz : v = 0#u8
      · have hne_f : (v != 0#u8) = false := bne_eq_false_iff_eq.mpr hvz
        have hlen_le : blocks.length ≤ Usize.max := blocks.property
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨b, hb, hbiff⟩ := ih k1 (by rw [hk1v]; omega)
        refine ⟨b, by simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hb], ?_⟩
        rw [hbiff, hk1v]
        constructor
        · rintro ⟨j, hj1, hj2, hjne⟩; exact ⟨j, by omega, hj2, hjne⟩
        · rintro ⟨j, hj1, hj2, hjne⟩
          by_cases hjk : j = k.val
          · subst hjk
            exfalso
            apply hjne
            rw [List.getElem?_eq_getElem hklt', ← hveq, hvz]
          · exact ⟨j, by omega, hj2, hjne⟩
      · have hne_t : (v != 0#u8) = true := bne_iff_ne.mpr hvz
        refine ⟨true, by simp only [hne_t, ↓reduceIte], ?_⟩
        simp only [true_iff]
        refine ⟨k.val, le_refl _, hklt, ?_⟩
        rw [List.getElem?_eq_getElem hklt', ← hveq]
        intro h; exact hvz (Option.some.inj h)
    · have hge : blocks.length ≤ k.val := by scalar_tac
      refine ⟨false, by simp only [hlt, ↓reduceIte], ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j h1 h2; omega

theorem any_marked_loop_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max) :
    ∀ (n : Nat) (k : Usize), k.val ≤ blocks.length → blocks.length - k.val ≤ n →
      ∃ b, reasm.any_marked_loop blocks k = ok b ∧
        (b = true ↔ ∃ j, k.val ≤ j ∧ j < blocks.length ∧ blocks.val[j]? ≠ some 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk_sub
    rw [reasm.any_marked_loop]
    obtain ⟨i, hi, hiv⟩ := usize_add8_ok k (by omega)
    have hnotle : ¬ (i <= Slice.len blocks) := by
      show ¬ (i.val ≤ blocks.length); omega
    obtain ⟨b, hb, hbiff⟩ := any_marked_tail_loop_spec blocks (blocks.length - k.val) k (le_refl _)
    refine ⟨b, ?_, hbiff⟩
    simp only [hi, bind_ok, hnotle, ↓reduceIte, reasm.any_marked_tail, hb]
  | succ n ih =>
    intro k hk_le hk_sub
    rw [reasm.any_marked_loop]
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
          if w != 0#u64 then ok true else reasm.any_marked_loop blocks i) =
          (if word != 0#u64 then ok true else reasm.any_marked_loop blocks i) := by
        simp only [hb0, hk1, hb1, hk2, hb2, hk3, hb3, hk4, hb4, hk5, hb5, hk6, hb6, hk7, hb7,
          lift, bind_ok, word]
      simp only [hi, bind_ok, hle, ↓reduceIte]
      rw [hbody]
      by_cases hwz : word = 0#u64
      · have hne_f : (word != 0#u64) = false := bne_eq_false_iff_eq.mpr hwz
        obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ :=
          (u64_from_le_bytes_eq_zero_iff b0 b1 b2 b3 b4 b5 b6 b7).mp hwz
        obtain ⟨b, hb, hbiff⟩ := ih i (by rw [hiv]; omega) (by rw [hiv]; omega)
        refine ⟨b, by simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hb], ?_⟩
        rw [hbiff, hiv]
        constructor
        · rintro ⟨j, hj1, hj2, hjne⟩; exact ⟨j, by omega, hj2, hjne⟩
        · rintro ⟨j, hj1, hj2, hjne⟩
          by_cases hge8 : k.val + 8 ≤ j
          · exact ⟨j, hge8, hj2, hjne⟩
          · exfalso
            apply hjne
            have hjl : j < blocks.val.length := by simpa [Slice.length] using hj2
            rw [List.getElem?_eq_getElem hjl]
            have hoff : j = k.val ∨ j = k.val + 1 ∨ j = k.val + 2 ∨ j = k.val + 3 ∨
                j = k.val + 4 ∨ j = k.val + 5 ∨ j = k.val + 6 ∨ j = k.val + 7 := by omega
            rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [← hb0v, hz0]
            · congr 1; rw [← hz1, hb1v]; congr 1; exact hk1v.symm
            · congr 1; rw [← hz2, hb2v]; congr 1; exact hk2v.symm
            · congr 1; rw [← hz3, hb3v]; congr 1; exact hk3v.symm
            · congr 1; rw [← hz4, hb4v]; congr 1; exact hk4v.symm
            · congr 1; rw [← hz5, hb5v]; congr 1; exact hk5v.symm
            · congr 1; rw [← hz6, hb6v]; congr 1; exact hk6v.symm
            · congr 1; rw [← hz7, hb7v]; congr 1; exact hk7v.symm
      · have hne_t : (word != 0#u64) = true := bne_iff_ne.mpr hwz
        refine ⟨true, by simp only [hne_t, ↓reduceIte], ?_⟩
        simp only [true_iff]
        by_contra hall
        push Not at hall
        have hat : ∀ m (hm : m < 8), blocks.val[k.val + m]'(by simp only [Slice.length] at h8; omega) = 0#u8 := by
          intro m hm
          have h0 := hall (k.val + m) (by omega) (by omega)
          rw [List.getElem?_eq_getElem (by simp only [Slice.length] at h8; omega)] at h0
          exact Option.some.inj h0
        apply hwz
        rw [u64_from_le_bytes_eq_zero_iff]
        refine ⟨by rw [hb0v]; exact hat 0 (by omega),
          by rw [hb1v]; exact Eq.trans (by congr 1) (hat 1 (by omega)),
          by rw [hb2v]; exact Eq.trans (by congr 1) (hat 2 (by omega)),
          by rw [hb3v]; exact Eq.trans (by congr 1) (hat 3 (by omega)),
          by rw [hb4v]; exact Eq.trans (by congr 1) (hat 4 (by omega)),
          by rw [hb5v]; exact Eq.trans (by congr 1) (hat 5 (by omega)),
          by rw [hb6v]; exact Eq.trans (by congr 1) (hat 6 (by omega)),
          by rw [hb7v]; exact Eq.trans (by congr 1) (hat 7 (by omega))⟩
    · obtain ⟨b, hb, hbiff⟩ := any_marked_tail_loop_spec blocks (blocks.length - k.val) k (le_refl _)
      refine ⟨b, ?_, hbiff⟩
      simp only [hi, bind_ok, hle, ↓reduceIte, reasm.any_marked_tail, hb]

theorem any_marked_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max) :
    ∃ b, reasm.any_marked blocks = ok b ∧
      (b = true ↔ ∃ j < blocks.length, blocks.val[j]? ≠ some 0#u8) := by
  obtain ⟨b, hb, hbiff⟩ := any_marked_loop_spec blocks hroom blocks.length 0#usize
    (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨b, hb, ?_⟩
  rw [hbiff]
  constructor
  · rintro ⟨j, _, hj, hne⟩; exact ⟨j, hj, hne⟩
  · rintro ⟨j, hj, hne⟩; exact ⟨j, Nat.zero_le _, hj, hne⟩

theorem all_marked_tail_loop_spec (blocks : Slice U8)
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

theorem all_marked_loop_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max)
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
        obtain ⟨ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ :=
          (u64_from_le_bytes_eq_ones_iff b0 b1 b2 b3 b4 b5 b6 b7).mp hw1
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
            · rw [← hb0v, ho0]
            · congr 1; rw [← ho1, hb1v]; congr 1; exact hk1v.symm
            · congr 1; rw [← ho2, hb2v]; congr 1; exact hk2v.symm
            · congr 1; rw [← ho3, hb3v]; congr 1; exact hk3v.symm
            · congr 1; rw [← ho4, hb4v]; congr 1; exact hk4v.symm
            · congr 1; rw [← ho5, hb5v]; congr 1; exact hk5v.symm
            · congr 1; rw [← ho6, hb6v]; congr 1; exact hk6v.symm
            · congr 1; rw [← ho7, hb7v]; congr 1; exact hk7v.symm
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
        refine ⟨by rw [hb0v]; exact hat 0 (by omega),
          by rw [hb1v]; exact Eq.trans (by congr 1) (hat 1 (by omega)),
          by rw [hb2v]; exact Eq.trans (by congr 1) (hat 2 (by omega)),
          by rw [hb3v]; exact Eq.trans (by congr 1) (hat 3 (by omega)),
          by rw [hb4v]; exact Eq.trans (by congr 1) (hat 4 (by omega)),
          by rw [hb5v]; exact Eq.trans (by congr 1) (hat 5 (by omega)),
          by rw [hb6v]; exact Eq.trans (by congr 1) (hat 6 (by omega)),
          by rw [hb7v]; exact Eq.trans (by congr 1) (hat 7 (by omega))⟩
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
end IpLayerReassemble
