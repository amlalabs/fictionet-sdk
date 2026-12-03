import FictionetLayerIp
import StorageLaws
import Library

/-! # Reassembly: storage laws, scalar and slice helpers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

/-! ### Storage laws, scalar helpers, layout, keys, and `minWake` -/

/-- `SliceLawful` for the two reassembly arenas (`Slots` and `Reassembly`). -/
def ReasmSliceLaws {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop :=
  Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst
    mem.coreconvertAsMutSelf_SlotsSliceSlotInst ∧
  Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
    mem.coreconvertAsMutSelf_ReassemblySliceU8Inst

theorem sliceLawful_as_mut {X T : Type}
    {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (hl : Machines.Storage.SliceLawful r m) (x : X) (s : Slice T)
    (href : core.convert.AsRef.as_ref r x = ok s) :
    ∃ back, core.convert.AsMut.as_mut m x = ok (s, back) ∧
      ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s' := by
  obtain ⟨s0, back, href0, hmut, hback⟩ := hl x
  rw [href, Result.ok.injEq] at href0
  subst href0
  exact ⟨back, hmut, hback⟩

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h32 | h64
  · rw [h32]; simp [U32.max, U32.numBits]
  · rw [h64]; simp [U64.max, U64.numBits]

theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [U64.max, U64.numBits]; rfl

theorem u64_max_sub_one :
    ∃ z : U64, core.num.U64.MAX - 1#u64 = ok z ∧ z.val = U64.max - 1 := by
  have h1 : (1#u64).val ≤ core.num.U64.MAX.val := by
    rw [u64_max_val]; simp [U64.max, U64.numBits]
  obtain ⟨z, hz, hv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) h1)
  exact ⟨z, hz, by rw [hv, u64_max_val]; rfl⟩

theorem head_val : reasm.HEAD.val = 128 := by
  unfold reasm.HEAD; rfl

theorem unknown_val : reasm.UNKNOWN.val = Usize.max := by
  unfold reasm.UNKNOWN core.num.Usize.MAX
  simp only [UScalar.ofNatCore_val_eq]

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Library.ok_of_spec (UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

theorem usize_add1_ok (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ z, x + 1#usize = ok z ∧ z.val = x.val + 1 := by
  have h1 : (1#usize).val = 1 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 1#usize (by rw [h1]; exact h)
  exact ⟨z, hz, by rw [hv, h1]⟩

theorem usize_add2_ok (x : Usize) (h : x.val + 2 ≤ Usize.max) :
    ∃ z, x + 2#usize = ok z ∧ z.val = x.val + 2 := by
  have h2 : (2#usize).val = 2 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 2#usize (by rw [h2]; exact h)
  exact ⟨z, hz, by rw [hv, h2]⟩

theorem usize_add3_ok (x : Usize) (h : x.val + 3 ≤ Usize.max) :
    ∃ z, x + 3#usize = ok z ∧ z.val = x.val + 3 := by
  have h3 : (3#usize).val = 3 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 3#usize (by rw [h3]; exact h)
  exact ⟨z, hz, by rw [hv, h3]⟩

theorem usize_add4_ok (x : Usize) (h : x.val + 4 ≤ Usize.max) :
    ∃ z, x + 4#usize = ok z ∧ z.val = x.val + 4 := by
  have h4 : (4#usize).val = 4 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 4#usize (by rw [h4]; exact h)
  exact ⟨z, hz, by rw [hv, h4]⟩

theorem usize_add5_ok (x : Usize) (h : x.val + 5 ≤ Usize.max) :
    ∃ z, x + 5#usize = ok z ∧ z.val = x.val + 5 := by
  have h5 : (5#usize).val = 5 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 5#usize (by rw [h5]; exact h)
  exact ⟨z, hz, by rw [hv, h5]⟩

theorem usize_add6_ok (x : Usize) (h : x.val + 6 ≤ Usize.max) :
    ∃ z, x + 6#usize = ok z ∧ z.val = x.val + 6 := by
  have h6 : (6#usize).val = 6 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 6#usize (by rw [h6]; exact h)
  exact ⟨z, hz, by rw [hv, h6]⟩

theorem usize_add7_ok (x : Usize) (h : x.val + 7 ≤ Usize.max) :
    ∃ z, x + 7#usize = ok z ∧ z.val = x.val + 7 := by
  have h7 : (7#usize).val = 7 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 7#usize (by rw [h7]; exact h)
  exact ⟨z, hz, by rw [hv, h7]⟩

theorem usize_add8_ok (x : Usize) (h : x.val + 8 ≤ Usize.max) :
    ∃ z, x + 8#usize = ok z ∧ z.val = x.val + 8 := by
  have h8 : (8#usize).val = 8 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 8#usize (by rw [h8]; exact h)
  exact ⟨z, hz, by rw [hv, h8]⟩

theorem u8_zero_ne_one : (0#u8 : U8) ≠ 1#u8 := by
  intro e; have : (0#u8).val = (1#u8).val := congrArg UScalar.val e; scalar_tac

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_sub_ok_u64 (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  Library.ok_of_spec (UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

theorem usize_div8_ok (x : Usize) :
    ∃ z, x / 8#usize = ok z ∧ z.val = x.val / 8 :=
  UScalar.div_spec x (y := 8#usize) (by scalar_tac)

/-- Ceiling division by 8 on `Nat`: `(n + 7) / 8`. -/
def ceilDiv8 (n : Nat) : Nat := (n + 7) / 8

theorem ceilDiv8_spec (x : Usize) :
    ∃ z, core.num.Usize.div_ceil x 8#usize = ok z ∧ z.val = ceilDiv8 x.val := by
  obtain ⟨z, hz, hlo, hhi⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec_bounds x 8#usize (by scalar_tac))
  refine ⟨z, hz, ?_⟩
  unfold ceilDiv8
  have h8 : (8#usize).val = 8 := by scalar_tac
  rw [h8] at hlo hhi
  omega


theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val]'(by simpa [Slice.length] using h) :=
  Library.ok_of_spec (Slice.index_usize_spec s i h)

theorem slice_index_mut_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧
      x = s.val[i.val]'(by simpa [Slice.length] using h) ∧
      back = Slice.set s i := by
  obtain ⟨⟨x, back⟩, hok, hx, hb⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec s i h)
  exact ⟨x, back, hok, hx, hb⟩

theorem slice_range_index_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok s1 ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  exact Library.ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } s (by scalar_tac) hb)

theorem slice_range_index_mut_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1 back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok (s1, back) ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val ∧
      ∀ s2, back s2 = s.setSlice! a.val s2.val := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
  obtain ⟨⟨s1, back⟩, hok, hv, hl, hbk⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := b } s (by scalar_tac) hb)
  exact ⟨s1, back, hok, hv, hl, hbk⟩

theorem slice_fill_u8_ok (s : Slice U8) (v : U8) :
    ∃ s', core.slice.Slice.fill core.clone.CloneU8 s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s v
    (by simp only [liftFun1, core.clone.impls.CloneU8.clone, WP.spec_ok]))

theorem slice_fill_slot_ok (s : Slice reasm.Slot) (v : reasm.Slot) :
    ∃ s', core.slice.Slice.fill reasm.Slot.Insts.CoreCloneClone s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  Library.ok_of_spec (core.slice.Slice.fill.spec reasm.Slot.Insts.CoreCloneClone s v
    (by simp only [reasm.Slot.Insts.CoreCloneClone.clone, WP.spec_ok]))

theorem slice_copy_u8_ok (s0 s1 : Slice U8) (h : s0.length = s1.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1 = ok s1 := by
  obtain ⟨r, hr, rfl⟩ := Library.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1 h)
  exact hr

end IpLayerReassemble
