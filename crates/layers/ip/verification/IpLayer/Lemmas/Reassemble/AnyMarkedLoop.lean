import IpLayer.Lemmas.Wire
import IpLayer.Effect.Constants

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `testBit_fold`, `and_eight`, `ecn_of_eq`, `ecn_rfc`, `ReasmSliceLaws`, `sliceLawful_as_mut`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

/-- The bits of a mask built by setting bit `c` for every `c` of a list. -/
theorem testBit_fold (codes : List Nat) (acc k : Nat) :
    (codes.foldl (fun acc c => acc ||| 2 ^ c) acc).testBit k =
      (acc.testBit k || decide (k ∈ codes)) := by
  induction codes generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : k = c
    · subst h; simp
    · have h' : ¬ c = k := fun e => h e.symm
      simp [h, h']

/-- A mask's bit 3 set, read as `&&& 8`. -/
theorem and_eight (n : Nat) : (n &&& 8 ≠ 0) ↔ n.testBit 3 = true := by
  have : n &&& 8 = n &&& 2 ^ 3 := rfl
  rw [this, Nat.and_two_pow]
  cases n.testBit 3 <;> simp

/-- The translated `ecn_of`. -/
theorem ecn_of_eq (seen first : U8) :
    reasm.ecn_of seen first =
      ok (if seen.val &&& 8 ≠ 0 then 3#u8 else first &&& 3#u8) := by
  unfold reasm.ecn_of
  simp only [lift]
  by_cases h : seen.val &&& 8 ≠ 0
  · simp [h]
  · have hv : (seen &&& 8#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and]
      simpa using h
    simp [hv, h]

/-- RFC 3168 section 5.3 (`EcnReassembly`): the codepoint the layer writes
into a reassembled datagram. `codes` are the fragments' ECN codepoints,
`seen` the mask the layer holds of them, `first` the offset-zero fragment's
TOS or Traffic Class bits (its codepoint is the low two). -/
theorem ecn_rfc (codes : List Nat) (seen first : U8)
    (hseen : seen.val = codes.foldl (fun acc c => acc ||| 2 ^ c) 0)
    (hfirst : first.val % 4 ∈ codes)
    (hmix : ¬ (0 ∈ codes ∧ 3 ∈ codes)) :
    ∃ r, reasm.ecn_of seen first = ok r ∧ FictionetSpec.Ip.EcnReassembly codes r.val := by
  have bit : (seen.val &&& 8 ≠ 0) ↔ 3 ∈ codes := by
    rw [and_eight, hseen, testBit_fold]
    simp
  rw [ecn_of_eq]
  refine ⟨_, rfl, ?_⟩
  by_cases ce : 3 ∈ codes
  · have hs : seen.val &&& 8 ≠ 0 := bit.mpr ce
    simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte]
    have three : (3#u8).val = 3 := rfl
    rw [three]
    refine ⟨by omega, fun _ => ⟨fun z => hmix ⟨z, ce⟩, rfl⟩, ?_⟩
    intro code _ all
    exact all 3 ce
  · have hs : ¬ (seen.val &&& 8 ≠ 0) := fun h => ce (bit.mp h)
    simp only [hs, ↓reduceIte]
    have hv : (first &&& 3#u8).val = first.val % 4 := by
      simp only [UScalar.val_and]
      have : (3#u8).val = 2 ^ 2 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    rw [hv]
    refine ⟨Nat.mod_lt _ (by decide), fun h => absurd h ce, ?_⟩
    intro code _ all
    exact all _ hfirst


section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-! ### Storage laws, scalar helpers, layout, keys, and `minWake` -/

/-- `SliceLawful` for the two reassembly arenas (`Slots` and `Reassembly`). -/
def ReasmSliceLaws
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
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
  obtain ⟨s0, back, hat⟩ := Machines.Storage.SliceLawful.fields_at hl x
  have href0 := hat.ref_eq
  have hmut := hat.mut_eq
  have hback := hat.back_ref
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
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) h1)
  exact ⟨z, hz, by rw [hv, u64_max_val]; rfl⟩

theorem head_val : reasm.HEAD.val = 128 := by
  rw [IpEffect.reasm_HEAD_eq]; rfl

theorem unknown_val : reasm.UNKNOWN.val = Usize.max := by
  unfold reasm.UNKNOWN core.num.Usize.MAX
  simp only [UScalar.ofNatCore_val_eq]

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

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
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_sub_ok_u64 (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  ok_of_spec (UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

theorem usize_div8_ok (x : Usize) :
    ∃ z, x / 8#usize = ok z ∧ z.val = x.val / 8 :=
  UScalar.div_spec x (y := 8#usize) (by scalar_tac)

/-- Ceiling division by 8 on `Nat`: `(n + 7) / 8`. -/
def ceilDiv8 (n : Nat) : Nat := (n + 7) / 8

theorem ceilDiv8_spec (x : Usize) :
    ∃ z, core.num.Usize.div_ceil x 8#usize = ok z ∧ z.val = ceilDiv8 x.val := by
  obtain ⟨z, hz, hlo, hhi⟩ := ok_of_spec (core.num.Usize.div_ceil.spec_bounds x 8#usize (by scalar_tac))
  refine ⟨z, hz, ?_⟩
  unfold ceilDiv8
  have h8 : (8#usize).val = 8 := by scalar_tac
  rw [h8] at hlo hhi
  omega

/-- Octets per slot in `reasm::slot_bytes`: `128 + dataMax + ceilDiv8 dataMax`. -/
def slotBytesNat (dataMax : Nat) : Nat := 128 + dataMax + ceilDiv8 dataMax

/-- Start offset of slot `i` in the flat reassembly octet arena. -/
def slotBase (dataMax i : Nat) : Nat := i * slotBytesNat dataMax

/-- Start offset of slot `i`'s block-mark table in the flat reassembly octet arena. -/
def slotBlocksOff (dataMax i : Nat) : Nat := slotBase dataMax i + 128 + dataMax

/-- Kept offset-zero header octets of slot `i`. -/
def slotHeadBytes (bs : Slice U8) (dataMax i head : Nat) : List U8 :=
  bs.val.slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128)

/-- Reassembled data octets of slot `i`, up to `len`. -/
def slotDataBytes (bs : Slice U8) (dataMax i len : Nat) : List U8 :=
  bs.val.slice (slotBase dataMax i + 128) (slotBase dataMax i + 128 + len)

/-- Contiguous unit slice (kept headers followed by data up to `len`) of slot `i`. -/
def slotUnitBytes (bs : Slice U8) (dataMax i head len : Nat) : List U8 :=
  bs.val.slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128 + len)

theorem slotUnitBytes_eq_append (bs : Slice U8) (dataMax i head len : Nat)
    (hhead : head ≤ 128) (hlen : slotBase dataMax i + 128 + len ≤ bs.val.length) :
    slotUnitBytes bs dataMax i head len =
      slotHeadBytes bs dataMax i head ++ slotDataBytes bs dataMax i len := by
  unfold slotUnitBytes slotHeadBytes slotDataBytes
  apply List.ext_getElem
  · simp only [List.length_append, List.slice_length]
    omega
  · intro k hk1 _
    have hlen_u : (bs.val.slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128 + len)).length =
        head + len := by
      rw [List.slice_length]; omega
    have hlen_h : (bs.val.slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128)).length = head := by
      rw [List.slice_length]; omega
    rw [List.getElem_slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128 + len) k bs.val
      ⟨hlen, by omega⟩]
    by_cases hkh : k < head
    · rw [List.getElem_append_left (by rw [hlen_h]; exact hkh),
        List.getElem_slice (slotBase dataMax i + 128 - head) (slotBase dataMax i + 128) k bs.val
          ⟨by omega, by omega⟩]
    · rw [List.getElem_append_right (by rw [hlen_h]; omega),
        List.getElem_slice (slotBase dataMax i + 128) (slotBase dataMax i + 128 + len) (k - _) bs.val
          ⟨hlen, by rw [hlen_h]; omega⟩]
      congr 1
      rw [hlen_h]
      omega

/-- `slot_bytes` answers for every size, `usize::MAX` when the octets do not fit. It is the
only proof that unfolds `reasm.slot_bytes`. -/
theorem slot_bytes_sat (data_max : Usize) :
    ∃ sb, reasm.slot_bytes data_max = ok sb ∧
      sb.val = min (slotBytesNat data_max.val) Usize.max := by
  obtain ⟨i1, hi1, hi1v⟩ := ceilDiv8_spec data_max
  refine ⟨core.num.Usize.saturating_add
    (core.num.Usize.saturating_add reasm.HEAD data_max) i1, ?_, ?_⟩
  · unfold reasm.slot_bytes
    simp only [lift, bind_ok, hi1]
  · rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq,
      UScalar.max_USize_eq, hi1v, head_val]
    unfold slotBytesNat
    omega

theorem slot_bytes_spec (data_max : Usize) (hdm : data_max.val ≤ 65472) :
    ∃ sb, reasm.slot_bytes data_max = ok sb ∧ sb.val = slotBytesNat data_max.val := by
  have hum := usize_max_ge
  obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_sat data_max
  refine ⟨sb, hsb, ?_⟩
  rw [hsbv]
  unfold slotBytesNat ceilDiv8
  omega

theorem base_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (hdm : r.data_max.val ≤ 65472)
    (hmul : idx.val * slotBytesNat r.data_max.val ≤ Usize.max) :
    ∃ b, reasm.Reassembly.base mem r idx = ok b ∧ b.val = slotBase r.data_max.val idx.val := by
  obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec r.data_max hdm
  obtain ⟨b, hb, hbv⟩ := usize_mul_ok idx sb (by rw [hsbv]; exact hmul)
  refine ⟨b, ?_, ?_⟩
  · unfold reasm.Reassembly.base
    rw [hsb, bind_ok, hb]
  · unfold slotBase
    rw [hbv, hsbv]

theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val]'(by simpa [Slice.length] using h) :=
  ok_of_spec (Slice.index_usize_spec s i h)

/-- `Slice.index_mut_usize s i` returns element `x` at `i` and the `back` that writes it. -/
structure SliceIndexMut {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length)
    (x : α) (back : α → Slice α) : Prop where
  ok_eq : Slice.index_mut_usize s i = ok (x, back)
  x_eq : x = s.val[i.val]'(by simpa [Slice.length] using h)
  back_eq : back = Slice.set s i

theorem slice_index_mut_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x back, SliceIndexMut s i h x back := by
  obtain ⟨⟨x, back⟩, hok, hx, hb⟩ := ok_of_spec (Slice.index_mut_usize_spec s i h)
  exact ⟨x, back, { ok_eq := hok, x_eq := hx, back_eq := hb }⟩

theorem slice_range_index_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok s1 ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  exact ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } s (by scalar_tac) hb)

/-- `s[a..b]` taken mutably: the subslice `s1` and the `back` that writes a subslice over it. -/
structure SliceRangeIndexMut (s : Slice U8) (a b : Usize) (s1 : Slice U8)
    (back : Slice U8 → Slice U8) : Prop where
  ok_eq : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s { start := a, «end» := b } = ok (s1, back)
  val_eq : s1.val = s.val.slice a.val b.val
  len_eq : s1.length = b.val - a.val
  back_eq : ∀ s2, back s2 = s.setSlice! a.val s2.val

theorem slice_range_index_mut_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1 back, SliceRangeIndexMut s a b s1 back := by
  obtain ⟨⟨s1, back⟩, hok, hv, hl, hbk⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := b } s (by scalar_tac) hb)
  exact ⟨s1, back,
    { ok_eq := by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact hok
      val_eq := hv
      len_eq := hl
      back_eq := hbk }⟩

theorem slice_fill_u8_ok (s : Slice U8) (v : U8) :
    ∃ s', core.slice.Slice.fill core.clone.CloneU8 s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s v
    (by simp only [liftFun1, core.clone.impls.CloneU8.clone, WP.spec_ok]))

theorem slice_fill_slot_ok (s : Slice reasm.Slot) (v : reasm.Slot) :
    ∃ s', core.slice.Slice.fill reasm.Slot.Insts.CoreCloneClone s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  ok_of_spec (core.slice.Slice.fill.spec reasm.Slot.Insts.CoreCloneClone s v
    (by simp only [reasm.Slot.Insts.CoreCloneClone.clone, WP.spec_ok]))

theorem slice_copy_u8_ok (s0 s1 : Slice U8) (h : s0.length = s1.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1 = ok s1 := by
  obtain ⟨r, hr, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1 h)
  exact hr

/-- Whether a slot phase is active (`Gathering` or `Abandoned`). -/
def _root_.fictionet_layer_ip.reasm.Phase.isActive : reasm.Phase → Bool
  | .Gathering => true
  | .Abandoned => true
  | .Free => false
  | .Held => false

/-- Alias for `reasm.Phase.isActive` inside `IpLayerReassemble`. -/
abbrev Phase.isActive := reasm.Phase.isActive

/-- The clamped wake timestamp of a slot deadline (`u64::MAX` maps to `u64::MAX - 1`). -/
def slotWake (deadline : U64) : Nat :=
  if deadline.val = U64.max then U64.max - 1 else deadline.val

/-- Per-slot wake contribution (`slotWake` when active, `U64.max` when inactive). -/
def slotWakeOpt (sl : reasm.Slot) : Nat :=
  if sl.phase.isActive then slotWake sl.deadline else U64.max

/-- Earliest wake timestamp across `slots`, starting from `init` (default `U64.max`). -/
def minWake (slots : List reasm.Slot) (init : Nat := U64.max) : Nat :=
  slots.foldl (fun acc sl =>
    if sl.phase.isActive && slotWake sl.deadline < acc then slotWake sl.deadline else acc) init

private theorem slotWake_lt_max (d : U64) : slotWake d < U64.max := by
  unfold slotWake
  have hle : d.val ≤ U64.max := by scalar_tac
  have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
  split_ifs with h <;> omega

private theorem minWake_eq_foldl_min (slots : List reasm.Slot) :
    ∀ acc, acc ≤ U64.max →
      minWake slots acc = slots.foldl (fun a sl => min a (slotWakeOpt sl)) acc := by
  induction slots with
  | nil => intro acc _; rfl
  | cons sl rest ih =>
    intro acc hacc
    unfold minWake
    simp only [List.foldl_cons]
    have hstep : (if sl.phase.isActive && slotWake sl.deadline < acc then slotWake sl.deadline else acc) =
        min acc (slotWakeOpt sl) := by
      unfold slotWakeOpt
      cases sl.phase.isActive
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.true_and, decide_eq_true_eq]
        split_ifs <;> omega
    rw [hstep]
    exact ih (min acc (slotWakeOpt sl)) (Nat.le_trans (Nat.min_le_left _ _) hacc)

private theorem foldl_min_init (l : List reasm.Slot) (a b : Nat) :
    l.foldl (fun acc sl => min acc (slotWakeOpt sl)) (min a b) =
      min a (l.foldl (fun acc sl => min acc (slotWakeOpt sl)) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hassoc : min (min a b) (slotWakeOpt x) = min a (min b (slotWakeOpt x)) := by omega
    rw [hassoc, ih]

theorem minWake_le_init (slots : List reasm.Slot) (init : Nat) (hi : init ≤ U64.max) :
    minWake slots init ≤ init := by
  rw [minWake_eq_foldl_min slots init hi]
  induction slots generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min init (slotWakeOpt x)) (Nat.le_trans (Nat.min_le_left _ _) hi))
      (Nat.min_le_left _ _)

theorem minWake_le_mem (slots : List reasm.Slot) (sl : reasm.Slot)
    (hmem : sl ∈ slots) (hact : sl.phase.isActive = true) :
    minWake slots U64.max ≤ slotWake sl.deadline := by
  rw [minWake_eq_foldl_min slots U64.max (le_refl _)]
  induction slots with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega, foldl_min_init]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [slotWakeOpt, hact, ↓reduceIte]
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih htail)

theorem minWake_eq_max_iff (slots : List reasm.Slot) :
    minWake slots U64.max = U64.max ↔ ∀ sl ∈ slots, sl.phase.isActive = false := by
  rw [minWake_eq_foldl_min slots U64.max (le_refl _)]
  induction slots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega, foldl_min_init]
    have hxs_le : xs.foldl (fun acc sl => min acc (slotWakeOpt sl)) U64.max ≤ U64.max := by
      rw [← minWake_eq_foldl_min xs U64.max (le_refl _)]
      exact minWake_le_init xs U64.max (le_refl _)
    have hx_le : slotWakeOpt x ≤ U64.max := by
      unfold slotWakeOpt
      cases x.phase.isActive
      · simp
      · simp; exact Nat.le_of_lt (slotWake_lt_max x.deadline)
    constructor
    · intro heq
      have hx_eq : slotWakeOpt x = U64.max := by omega
      have hxs_eq : xs.foldl (fun acc sl => min acc (slotWakeOpt sl)) U64.max = U64.max := by omega
      refine ⟨?_, ih.mp hxs_eq⟩
      cases hxa : x.phase.isActive with
      | false => rfl
      | true =>
        simp only [slotWakeOpt, hxa, ↓reduceIte] at hx_eq
        exact absurd hx_eq (Nat.ne_of_lt (slotWake_lt_max x.deadline))
    · rintro ⟨hxa, hrest⟩
      have hxs_eq := ih.mpr hrest
      rw [hxs_eq]
      simp only [slotWakeOpt, hxa, Bool.false_eq_true, ↓reduceIte, Nat.min_self]

theorem minWake_set_from_inactive (slots : List reasm.Slot) (i : Nat) (sl' : reasm.Slot)
    (hi : i < slots.length) (hinact : (slots[i]'hi).phase.isActive = false)
    (hact' : sl'.phase.isActive = true) :
    minWake (slots.set i sl') U64.max = min (minWake slots U64.max) (slotWake sl'.deadline) := by
  rw [minWake_eq_foldl_min _ U64.max (le_refl _), minWake_eq_foldl_min _ U64.max (le_refl _)]
  induction slots generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons]
      simp only [List.getElem_cons_zero] at hinact
      have h1 : min U64.max (slotWakeOpt sl') = min (slotWake sl'.deadline) U64.max := by
        simp only [slotWakeOpt, hact', ↓reduceIte]
        have := slotWake_lt_max sl'.deadline; omega
      have h2 : min U64.max (slotWakeOpt x) = U64.max := by
        simp only [slotWakeOpt, hinact, Bool.false_eq_true, ↓reduceIte, Nat.min_self]
      rw [h1, foldl_min_init, h2]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.foldl_cons]
      simp only [List.getElem_cons_succ] at hinact
      have hk : k < xs.length := by simp at hi; omega
      rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega,
        foldl_min_init, foldl_min_init, ih k hk hinact]
      omega

theorem minWake_set_same_wake (slots : List reasm.Slot) (i : Nat) (sl' : reasm.Slot)
    (hi : i < slots.length) (hsame : slotWakeOpt sl' = slotWakeOpt (slots[i]'hi)) :
    minWake (slots.set i sl') U64.max = minWake slots U64.max := by
  rw [minWake_eq_foldl_min _ U64.max (le_refl _), minWake_eq_foldl_min _ U64.max (le_refl _)]
  induction slots generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons]
      simp only [List.getElem_cons_zero] at hsame
      rw [hsame]
    | succ k =>
      simp only [List.set_cons_succ, List.foldl_cons]
      simp only [List.getElem_cons_succ] at hsame
      have hk : k < xs.length := by simp at hi; omega
      rw [show min U64.max (slotWakeOpt x) = min (slotWakeOpt x) U64.max by omega,
        foldl_min_init, foldl_min_init, ih k hk hsame]

/-- The `rfc/ip` reassembly key represented by a concrete `reasm.Key`. -/
def keyOf (k : reasm.Key) : FictionetSpec.Ip.Host.Key :=
  match k.version with
  | .V4 => .v4 (natBytes 4 k.source.val) (natBytes 4 k.destination.val) k.protocol.val k.id.val
  | .V6 => .v6 (natBytes 16 k.source.val) (natBytes 16 k.destination.val) k.id.val

/-- Canonical field bounds on a `reasm.Key` ensuring `keyOf` is injective. -/
def KeyCanonical (k : reasm.Key) : Prop :=
  match k.version with
  | .V4 => k.source.val < 2 ^ 32 ∧ k.destination.val < 2 ^ 32 ∧ k.id.val < 2 ^ 16
  | .V6 => k.protocol = 0#u8

theorem keyOf_inj {a b : reasm.Key} (ha : KeyCanonical a) (hb : KeyCanonical b)
    (heq : keyOf a = keyOf b) : a = b := by
  cases a with
  | mk sa da ida va pa =>
    cases b with
    | mk sb db idb vb pb =>
      cases va <;> cases vb <;> simp only [keyOf, KeyCanonical] at ha hb heq
      · obtain ⟨hsrc, hdst, hpr, hid⟩ := FictionetSpec.Ip.Host.Key.v4.inj heq
        have hs : sa = sb := UScalar.eq_of_val_eq (natBytes4_inj _ _ ha.1 hb.1 hsrc)
        have hd : da = db := UScalar.eq_of_val_eq (natBytes4_inj _ _ ha.2.1 hb.2.1 hdst)
        have hp : pa = pb := UScalar.eq_of_val_eq hpr
        have hi : ida = idb := UScalar.eq_of_val_eq hid
        subst hs hd hp hi
        rfl
      · cases heq
      · cases heq
      · obtain ⟨hsrc, hdst, hid⟩ := FictionetSpec.Ip.Host.Key.v6.inj heq
        have hs : sa = sb := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hsrc)
        have hd : da = db := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hdst)
        have hi : ida = idb := UScalar.eq_of_val_eq hid
        rw [ha, hb]
        subst hs hd hi
        rfl

theorem same_key_spec (a b : reasm.Key) :
    ∃ res, reasm.same_key a b = ok res ∧ (res = true ↔ a = b) := by
  cases a with
  | mk sa da ida va pa =>
    cases b with
    | mk sb db idb vb pb =>
      unfold reasm.same_key
      cases va <;> cases vb
      · refine ⟨((((true && decide (sa = sb)) && decide (da = db)) && decide (pa = pb)) && decide (ida = idb)),
            by simp only [bind_ok], ?_⟩
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, reasm.Key.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · refine ⟨false, by simp only [bind_ok, Bool.false_and], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h; exact reasm.Version.noConfusion (congrArg reasm.Key.version h)
      · refine ⟨false, by simp only [bind_ok, Bool.false_and], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h; exact reasm.Version.noConfusion (congrArg reasm.Key.version h)
      · refine ⟨((((true && decide (sa = sb)) && decide (da = db)) && decide (pa = pb)) && decide (ida = idb)),
            by simp only [bind_ok], ?_⟩
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, reasm.Key.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-! ### Pairwise distinct-key list helpers -/

theorem list_take_set {α : Type} (l : List α) (n i : Nat) (x : α) :
    (l.set i x).take n = (l.take n).set i x := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set]
  · intro k hk1 hk2
    rw [List.getElem_take]
    by_cases hik : i = k
    · subst hik
      rw [List.getElem_set_self, List.getElem_set_self]
    · rw [List.getElem_set_ne hik, List.getElem_set_ne hik, List.getElem_take]

/-! ### `any_marked` and `all_marked` -/

private theorem u64_from_le_bytes_inj (a b : Std.Array U8 8#usize) :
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

private theorem u64_zero_from_le_bytes :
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

private theorem u64_ones_from_le_bytes :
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

/-- Each of the eight octets `b0`..`b7` is `c`, by name. -/
structure Bytes8Eq (c b0 b1 b2 b3 b4 b5 b6 b7 : U8) : Prop where
  byte0 : b0 = c
  byte1 : b1 = c
  byte2 : b2 = c
  byte3 : b3 = c
  byte4 : b4 = c
  byte5 : b5 = c
  byte6 : b6 = c
  byte7 : b7 = c

private theorem bytes8_list_eq_iff (c b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    [b0, b1, b2, b3, b4, b5, b6, b7] = [c, c, c, c, c, c, c, c] ↔
      Bytes8Eq c b0 b1 b2 b3 b4 b5 b6 b7 := by
  constructor
  · intro h
    injection h with h0 h
    injection h with h1 h
    injection h with h2 h
    injection h with h3 h
    injection h with h4 h
    injection h with h5 h
    injection h with h6 h
    injection h with h7 _
    exact { byte0 := h0, byte1 := h1, byte2 := h2, byte3 := h3, byte4 := h4, byte5 := h5,
            byte6 := h6, byte7 := h7 }
  · intro h
    rw [h.byte0, h.byte1, h.byte2, h.byte3, h.byte4, h.byte5, h.byte6, h.byte7]

private theorem u64_from_le_bytes_eq_zero_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) = 0#u64 ↔
      Bytes8Eq 0#u8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  rw [← u64_zero_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val]
  exact bytes8_list_eq_iff _ _ _ _ _ _ _ _ _

theorem u64_from_le_bytes_eq_ones_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) =
      72340172838076673#u64 ↔
      Bytes8Eq 1#u8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  rw [← u64_ones_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val]
  exact bytes8_list_eq_iff _ _ _ _ _ _ _ _ _

private theorem any_marked_tail_loop_spec (blocks : Slice U8) :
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

private theorem any_marked_loop_spec (blocks : Slice U8) (hroom : blocks.length + 8 ≤ Usize.max) :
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
        have hz := (u64_from_le_bytes_eq_zero_iff b0 b1 b2 b3 b4 b5 b6 b7).mp hwz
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
            · rw [← hb0v, hz.byte0]
            · congr 1; rw [← hz.byte1, hb1v]; congr 1; exact hk1v.symm
            · congr 1; rw [← hz.byte2, hb2v]; congr 1; exact hk2v.symm
            · congr 1; rw [← hz.byte3, hb3v]; congr 1; exact hk3v.symm
            · congr 1; rw [← hz.byte4, hb4v]; congr 1; exact hk4v.symm
            · congr 1; rw [← hz.byte5, hb5v]; congr 1; exact hk5v.symm
            · congr 1; rw [← hz.byte6, hb6v]; congr 1; exact hk6v.symm
            · congr 1; rw [← hz.byte7, hb7v]; congr 1; exact hk7v.symm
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
        exact { byte0 := (by rw [hb0v]; exact hat 0 (by omega))
                byte1 := (by rw [hb1v]; exact Eq.trans (by congr 1) (hat 1 (by omega)))
                byte2 := (by rw [hb2v]; exact Eq.trans (by congr 1) (hat 2 (by omega)))
                byte3 := (by rw [hb3v]; exact Eq.trans (by congr 1) (hat 3 (by omega)))
                byte4 := (by rw [hb4v]; exact Eq.trans (by congr 1) (hat 4 (by omega)))
                byte5 := (by rw [hb5v]; exact Eq.trans (by congr 1) (hat 5 (by omega)))
                byte6 := (by rw [hb6v]; exact Eq.trans (by congr 1) (hat 6 (by omega)))
                byte7 := (by rw [hb7v]; exact Eq.trans (by congr 1) (hat 7 (by omega))) }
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

end Engine

end IpLayerReassemble
