import FictionetLayerIp
import Ip.Facts.ProtoSpec
import IpLayerWire
import IpLayerRuns
import StorageLaws

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

The first section (`ecn_rfc`) proves RFC 3168 section 5.3 for `reasm::ecn_of`.
The remainder verifies the full multi-slot IPv4/IPv6 reassembly engine
(`layers/ip/src/reasm.rs`) under `Machines.Storage.SliceLawful` against
`FictionetSpec.Ip.Host.Whole`:

* `ReasmWf` / `SlotWf`: structural well-formedness of the slots and flat octet
  arena for arbitrary `count ≥ 0`, `data_max ≤ 65472`, `data_max % 8 = 0`.
* `ReasmInv`: links an unheld `reasm.Reassembly` to `qr : List (Host.Key × Host.Reassembly)`.
* `ReasmHeldInv`: links the transient `Phase.Held` state (one slot handed up,
  all other active slots matching `qr`).
* Full specifications for `new`, `slot`, `wake`, `find`, `first_free`, `open`,
  `recount`, `free`, `abandon`, `expired`, `ends`, `mark_ecn`, `place`,
  `keep_headers`, `complete`, `unit`, `unit_mut`, `hold`, `held`, and `release`.
* `reasm_drain_recoverable`: any `Whole.State` whose IPv4 reassembly entries are
  silently expirable (and arbitrary IPv6 entries) can be drained to `reasm = []`
  via `expireReasm4`/`expireReasm6` at a timestamp `t' ≥ t` with zero I/O and
  `owed` unchanged; `reasm_drain_recoverable_with_owe` handles general IPv4
  entries that emit ICMPv4 Time Exceeded frames. -/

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

#print axioms ecn_rfc

/-! ## Multi-slot IPv4/IPv6 reassembly engine (`layers/ip/src/reasm.rs`) -/

section Engine

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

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

private theorem sliceLawful_as_mut {X T : Type}
    {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (hl : Machines.Storage.SliceLawful r m) (x : X) (s : Slice T)
    (href : core.convert.AsRef.as_ref r x = ok s) :
    ∃ back, core.convert.AsMut.as_mut m x = ok (s, back) ∧
      ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s' := by
  obtain ⟨s0, back, href0, hmut, hback⟩ := hl x
  rw [href, Result.ok.injEq] at href0
  subst href0
  exact ⟨back, hmut, hback⟩

private theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h32 | h64
  · rw [h32]; simp [U32.max, U32.numBits]
  · rw [h64]; simp [U64.max, U64.numBits]

private theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [U64.max, U64.numBits]; rfl

private theorem u64_max_sub_one :
    ∃ z : U64, core.num.U64.MAX - 1#u64 = ok z ∧ z.val = U64.max - 1 := by
  have h1 : (1#u64).val ≤ core.num.U64.MAX.val := by
    rw [u64_max_val]; simp [U64.max, U64.numBits]
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) h1)
  exact ⟨z, hz, by rw [hv, u64_max_val]; rfl⟩

private theorem head_val : reasm.HEAD.val = 128 := by
  unfold reasm.HEAD; rfl

private theorem unknown_val : reasm.UNKNOWN.val = Usize.max := by
  unfold reasm.UNKNOWN core.num.Usize.MAX
  simp only [UScalar.ofNatCore_val_eq]

private theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

private theorem usize_add1_ok (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ z, x + 1#usize = ok z ∧ z.val = x.val + 1 := by
  have h1 : (1#usize).val = 1 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 1#usize (by rw [h1]; exact h)
  exact ⟨z, hz, by rw [hv, h1]⟩

private theorem usize_add2_ok (x : Usize) (h : x.val + 2 ≤ Usize.max) :
    ∃ z, x + 2#usize = ok z ∧ z.val = x.val + 2 := by
  have h2 : (2#usize).val = 2 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 2#usize (by rw [h2]; exact h)
  exact ⟨z, hz, by rw [hv, h2]⟩

private theorem usize_add3_ok (x : Usize) (h : x.val + 3 ≤ Usize.max) :
    ∃ z, x + 3#usize = ok z ∧ z.val = x.val + 3 := by
  have h3 : (3#usize).val = 3 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 3#usize (by rw [h3]; exact h)
  exact ⟨z, hz, by rw [hv, h3]⟩

private theorem usize_add4_ok (x : Usize) (h : x.val + 4 ≤ Usize.max) :
    ∃ z, x + 4#usize = ok z ∧ z.val = x.val + 4 := by
  have h4 : (4#usize).val = 4 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 4#usize (by rw [h4]; exact h)
  exact ⟨z, hz, by rw [hv, h4]⟩

private theorem usize_add5_ok (x : Usize) (h : x.val + 5 ≤ Usize.max) :
    ∃ z, x + 5#usize = ok z ∧ z.val = x.val + 5 := by
  have h5 : (5#usize).val = 5 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 5#usize (by rw [h5]; exact h)
  exact ⟨z, hz, by rw [hv, h5]⟩

private theorem usize_add6_ok (x : Usize) (h : x.val + 6 ≤ Usize.max) :
    ∃ z, x + 6#usize = ok z ∧ z.val = x.val + 6 := by
  have h6 : (6#usize).val = 6 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 6#usize (by rw [h6]; exact h)
  exact ⟨z, hz, by rw [hv, h6]⟩

private theorem usize_add7_ok (x : Usize) (h : x.val + 7 ≤ Usize.max) :
    ∃ z, x + 7#usize = ok z ∧ z.val = x.val + 7 := by
  have h7 : (7#usize).val = 7 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 7#usize (by rw [h7]; exact h)
  exact ⟨z, hz, by rw [hv, h7]⟩

private theorem usize_add8_ok (x : Usize) (h : x.val + 8 ≤ Usize.max) :
    ∃ z, x + 8#usize = ok z ∧ z.val = x.val + 8 := by
  have h8 : (8#usize).val = 8 := by scalar_tac
  obtain ⟨z, hz, hv⟩ := usize_add_ok x 8#usize (by rw [h8]; exact h)
  exact ⟨z, hz, by rw [hv, h8]⟩

private theorem u8_zero_ne_one : (0#u8 : U8) ≠ 1#u8 := by
  intro e; have : (0#u8).val = (1#u8).val := congrArg UScalar.val e; scalar_tac

private theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

private theorem usize_sub_ok_u64 (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

private theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  ok_of_spec (UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact h))

private theorem usize_div8_ok (x : Usize) :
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

theorem slot_bytes_spec (data_max : Usize) (hdm : data_max.val ≤ 65472) :
    ∃ sb, reasm.slot_bytes data_max = ok sb ∧ sb.val = slotBytesNat data_max.val := by
  have hum := usize_max_ge
  obtain ⟨i, hi, hiv⟩ := usize_add_ok reasm.HEAD data_max (by rw [head_val]; omega)
  obtain ⟨i1, hi1, hi1v⟩ := ceilDiv8_spec data_max
  have hc : ceilDiv8 data_max.val ≤ 8184 := by unfold ceilDiv8; omega
  obtain ⟨sb, hsb, hsbv⟩ := usize_add_ok i i1 (by rw [hiv, hi1v, head_val]; omega)
  refine ⟨sb, ?_, ?_⟩
  · unfold reasm.slot_bytes
    rw [hi, bind_ok, hi1, bind_ok, hsb]
  · unfold slotBytesNat
    rw [hsbv, hiv, hi1v, head_val]

theorem base_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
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

private theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val]'(by simpa [Slice.length] using h) :=
  ok_of_spec (Slice.index_usize_spec s i h)

private theorem slice_index_mut_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧
      x = s.val[i.val]'(by simpa [Slice.length] using h) ∧
      back = Slice.set s i := by
  obtain ⟨⟨x, back⟩, hok, hx, hb⟩ := ok_of_spec (Slice.index_mut_usize_spec s i h)
  exact ⟨x, back, hok, hx, hb⟩

private theorem slice_range_index_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok s1 ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  exact ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } s (by scalar_tac) hb)

private theorem slice_range_index_mut_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1 back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok (s1, back) ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val ∧
      ∀ s2, back s2 = s.setSlice! a.val s2.val := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
  obtain ⟨⟨s1, back⟩, hok, hv, hl, hbk⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := a, «end» := b } s (by scalar_tac) hb)
  exact ⟨s1, back, hok, hv, hl, hbk⟩

private theorem slice_fill_u8_ok (s : Slice U8) (v : U8) :
    ∃ s', core.slice.Slice.fill core.clone.CloneU8 s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s v
    (by simp only [liftFun1, core.clone.impls.CloneU8.clone, WP.spec_ok]))

private theorem slice_fill_slot_ok (s : Slice reasm.Slot) (v : reasm.Slot) :
    ∃ s', core.slice.Slice.fill reasm.Slot.Insts.CoreCloneClone s v = ok s' ∧
      s'.length = s.length ∧ s'.val = List.replicate s.length v :=
  ok_of_spec (core.slice.Slice.fill.spec reasm.Slot.Insts.CoreCloneClone s v
    (by simp only [reasm.Slot.Insts.CoreCloneClone.clone, WP.spec_ok]))

private theorem slice_copy_u8_ok (s0 s1 : Slice U8) (h : s0.length = s1.length) :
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

private theorem list_take_set {α : Type} (l : List α) (n i : Nat) (x : α) :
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

private theorem u64_from_le_bytes_eq_zero_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) = 0#u64 ↔
      b0 = 0#u8 ∧ b1 = 0#u8 ∧ b2 = 0#u8 ∧ b3 = 0#u8 ∧
      b4 = 0#u8 ∧ b5 = 0#u8 ∧ b6 = 0#u8 ∧ b7 = 0#u8 := by
  rw [← u64_zero_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val, List.cons.injEq, and_true]

private theorem u64_from_le_bytes_eq_ones_iff (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) =
      72340172838076673#u64 ↔
      b0 = 1#u8 ∧ b1 = 1#u8 ∧ b2 = 1#u8 ∧ b3 = 1#u8 ∧
      b4 = 1#u8 ∧ b5 = 1#u8 ∧ b6 = 1#u8 ∧ b7 = 1#u8 := by
  rw [← u64_ones_from_le_bytes, u64_from_le_bytes_inj]
  simp only [Array.make_val, List.cons.injEq, and_true]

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

/-! ### Reassembly invariants (`SlotWf`, `SlotMatches`, `ReasmWf`, `ReasmInv`, `ReasmHeldInv`) -/

/-- Structural well-formedness of a single slot `i` in `bs`, without the bound that ties `total` to `reach`. -/
structure SlotWfNT (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop where
  blocks01 : ∀ b < dataMax / 8,
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8 ∨
    bs.val[slotBlocksOff dataMax i + b]? = some 1#u8
  freeClean : sl.phase = .Free → ∀ b < dataMax / 8,
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  reachBound : sl.reach.val ≤ dataMax
  headBound : sl.phase ≠ .Free → sl.head.val ≤ 128
  zeroBound : sl.phase ≠ .Free → sl.zero.val ≤ sl.reach.val
  tailClean : sl.phase ≠ .Free → ∀ b, ceilDiv8 sl.reach.val ≤ b → b < dataMax / 8 →
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  keyCanon : sl.phase ≠ .Free → KeyCanonical sl.key

/-- A slot's end `total` is unknown or at least its `reach`, and within the data area. -/
abbrev SlotTotalOk (dataMax : Nat) (sl : reasm.Slot) : Prop :=
  sl.phase ≠ .Free →
    sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ dataMax)

/-- Structural well-formedness of a single slot `i` in `bs`. -/
structure SlotWf (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop
    extends SlotWfNT dataMax bs i sl where
  totalBound : SlotTotalOk dataMax sl

/-- Well-formedness of slot `i`, except that slot `x` may have a `total` below its `reach`: the state
between `place` and `ends` of an arriving IPv6 fragment, where the end check is still to come. -/
def SlotWfExc (x : Nat) (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop :=
  SlotWfNT dataMax bs i sl ∧ (i ≠ x → SlotTotalOk dataMax sl)

theorem SlotWf.toExc {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWf dataMax bs i sl) (x : Nat) : SlotWfExc x dataMax bs i sl :=
  ⟨h.toSlotWfNT, fun _ => h.totalBound⟩

theorem SlotWfExc.toWf {x dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs i sl) (hne : i ≠ x) : SlotWf dataMax bs i sl :=
  { h.1 with totalBound := h.2 hne }

theorem SlotWfExc.toWf_of_total {x dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs i sl) (ht : SlotTotalOk dataMax sl) : SlotWf dataMax bs i sl :=
  { h.1 with totalBound := ht }

/-- Semantic match between an active concrete slot `i` (`Gathering` or `Abandoned`)
and an RFC reassembly entry `(k, q)` under host configuration `cfg`. -/
structure SlotMatches (cfg : HostConfig) (dataMax : Nat) (bs : Slice U8) (i : Nat)
    (sl : reasm.Slot) (k : FictionetSpec.Ip.Host.Key)
    (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  keyEq : k = keyOf sl.key
  keyCanon : KeyCanonical sl.key
  phaseMatch : (sl.phase = .Gathering ∧ q.abandoned = false) ∨
    (sl.phase = .Abandoned ∧ q.abandoned = true)
  deadlineEq : sl.deadline.val = min U64.max (q.first + timeout cfg k)
  firstEq : sl.first.val = q.first
  timeoutEq : sl.timeout_ms.val = timeout cfg k
  lastWitness : sl.phase = .Gathering → ∀ n, q.last = some n →
    ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n
  gathering : sl.phase = .Gathering →
    ((sl.total = reasm.UNKNOWN ∧ q.last = none) ∨
     (sl.total ≠ reasm.UNKNOWN ∧ q.last = some sl.total.val)) ∧
    sl.reach.val = q.reach ∧
    (∀ f ∈ q.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → q.last = some f.finish)) ∧
    (∀ b < dataMax / 8,
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
        ∃ f ∈ q.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish) ∧
    (∀ pos, (∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ q.fragments, ∃ u : U8,
        bs.val[slotBase dataMax i + 128 + pos]? = some u ∧
        f.byteAt pos = some (UInt8.ofBitVec u.bv)) ∧
    sl.ecn.val = (q.fragments.map Fragment.ecn).foldl (fun acc c => acc ||| 2 ^ c) 0 ∧
    (sl.ecn.val &&& 9) ≠ 9 ∧
    (sl.head.val = 0 ↔ q.zero = none) ∧
    (∀ z, q.zero = some z →
      0 < sl.head.val ∧ sl.head.val ≤ 128 ∧
      z.linkGroup = (linkOf sl.cast != .unicast) ∧
      (match sl.key.version with
       | .V4 =>
         wire (slotHeadBytes bs dataMax i sl.head.val) = z.header ∧
         20 ≤ sl.head.val ∧ sl.head.val ≤ 60 ∧
         z.invoking.length = sl.head.val + sl.zero.val ∧
         z.invoking.take sl.head.val = z.header ∧
         wire (sl.zero_quote.val.take (min sl.zero.val 8)) =
           (z.invoking.drop sl.head.val).take (min sl.zero.val 8) ∧
         FictionetSpec.Ip.V4HeaderTrusted z.invoking ∧
         FictionetSpec.Ip.v4FragmentOffset z.invoking = 0 ∧
         FictionetSpec.Ip.v4MF z.invoking = true ∧
         FictionetSpec.Ip.v4HeaderLen z.invoking = sl.head.val ∧
         FictionetSpec.Ip.v4TotalLength z.invoking = z.invoking.length ∧
         source4 z.invoking = natBytes 4 (sl.key.source.val % 2 ^ 32) ∧
         destination4 z.invoking = natBytes 4 (sl.key.destination.val % 2 ^ 32) ∧
         destined4 cfg (destination4 z.invoking) = true ∧
         FictionetSpec.Ip.v4Protocol z.invoking = sl.key.protocol.val ∧
         byteAt z.header 1 % 4 ∈ q.fragments.map Fragment.ecn
       | .V6 =>
         sl.zero.val ≤ dataMax ∧
         sl.next.val = z.nextHeader ∧
         sl.field.val = z.nextHeaderField ∧
         (wire (slotHeadBytes bs dataMax i sl.head.val)).set sl.field.val
           (UInt8.ofNat sl.next.val) = z.header ∧
         z.invoking = wire (slotHeadBytes bs dataMax i sl.head.val) ++
           wire sl.zero_quote.val ++
           wire (slotDataBytes bs dataMax i sl.zero.val) ∧
         byteAt z.header 1 / 16 % 4 ∈ q.fragments.map Fragment.ecn ∧
         (∃ f0 ∈ q.fragments, f0.start = 0 ∧ f0.finish = sl.zero.val ∧ f0.more = true)))

/-- Structural invariant of `reasm.Reassembly`, preserved by every primitive method
including intermediate steps of `v4::fragment`, `v6::gather`, and `unit_mut`. -/
structure ReasmWf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65472
  dataMaxAligned : r.data_max.val % 8 = 0
  holdingBound : r.holding.val ≤ r.count.val
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
    ∃ (hcnt : r.count.val ≤ ss.length),
      r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
      (∀ (i : Nat) (hi : i < r.count.val),
        SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
      (∀ (i : Nat) (hi : i < r.count.val),
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val) ∧
      (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
        i ≠ j →
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
        (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key)

/-- `ReasmWf` except that slot `x` may have a `total` below its `reach` (`SlotWfExc`): the state of an IPv6
reassembly between `place` and `ends`. -/
structure ReasmWfExc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (x : Nat) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65472
  dataMaxAligned : r.data_max.val % 8 = 0
  holdingBound : r.holding.val ≤ r.count.val
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
    ∃ (hcnt : r.count.val ≤ ss.length),
      r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
      (∀ (i : Nat) (hi : i < r.count.val),
        SlotWfExc x r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
      (∀ (i : Nat) (hi : i < r.count.val),
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val) ∧
      (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
        i ≠ j →
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
        (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
        (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key)

theorem ReasmWf.toExc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (h : ReasmWf mem r) (x : Nat) :
    ReasmWfExc mem r x := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := h.memSlices
  exact { laws := h.laws, dataMaxBound := h.dataMaxBound, dataMaxAligned := h.dataMaxAligned,
          holdingBound := h.holdingBound,
          memSlices := ⟨ss, bs, hss, hbs, hcnt, hblen, fun i hi => (hswfs i hi).toExc x, hheld, huniq⟩ }

/-- A well-formed `ReasmWfExc` whose slot `x` has an acceptable `total` is a `ReasmWf`. -/
theorem ReasmWfExc.toWf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {x : Nat} (h : ReasmWfExc mem r x)
    (hx : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (hl : x < ss.val.length), SlotTotalOk r.data_max.val (ss.val[x]'hl)) : ReasmWf mem r := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := h.memSlices
  refine { laws := h.laws, dataMaxBound := h.dataMaxBound, dataMaxAligned := h.dataMaxAligned,
           holdingBound := h.holdingBound,
           memSlices := ⟨ss, bs, hss, hbs, hcnt, hblen, fun i hi => ?_, hheld, huniq⟩ }
  by_cases hix : i = x
  · subst hix
    exact (hswfs i hi).toWf_of_total (hx ss hss _)
  · exact (hswfs i hi).toWf hix

/-- Full invariant relating a `reasm.Reassembly` `r` to the RFC host's active
reassembly table `qr : List (Host.Key × Host.Reassembly)` (allowing an optional
held slot `r.holding < r.count`, which is not active). Supports arbitrary
`r.count.val ≥ 0`, `r.data_max.val ≤ 65472`, `r.data_max.val % 8 = 0`. -/
structure ReasmInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop where
  wf : ReasmWf mem r
  pairwise : qr.Pairwise (fun a b => a.1 ≠ b.1)
  matchSlices : ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length),
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)

/-- Transient held-slot invariant: slot `heldAt < r.count` is in `Phase.Held`
with `r.holding = heldAt` and key `heldKey`, while all active slots (`≠ heldAt`)
match `qr` (with `heldKey` removed from `qr`). -/
structure ReasmHeldInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key) : Prop where
  wf : ReasmWf mem r
  holdingEq : r.holding = heldAt
  heldLt : heldAt.val < r.count.val
  notInQr : ∀ q, (heldKey, q) ∉ qr
  pairwise : qr.Pairwise (fun a b => a.1 ≠ b.1)
  matchSlices : ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (hh : heldAt.val < ss.val.length), keyOf (ss.val[heldAt.val]'hh).key = heldKey) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length),
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)

theorem ReasmHeldInv.toReasmInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {heldAt : Usize} {heldKey : FictionetSpec.Ip.Host.Key}
    (h : ReasmHeldInv mem cfg r qr heldAt heldKey) : ReasmInv mem cfg r qr :=
  { wf := h.wf
    pairwise := h.pairwise
    matchSlices := fun ss bs hss hbs =>
      let ⟨he, _, ha, hq⟩ := h.matchSlices ss bs hss hbs
      ⟨he, ha, hq⟩ }

/-! ### Frame preservation helpers for memory updates -/

theorem slotWf_of_mem_eq {dataMax : Nat} {bs bs' : Slice U8} {i : Nat} {sl : reasm.Slot}
    (halign : dataMax % 8 = 0)
    (heq : ∀ p, slotBase dataMax i ≤ p → p < slotBase dataMax (i + 1) → bs'.val[p]? = bs.val[p]?)
    (hwf : SlotWf dataMax bs i sl) :
    SlotWf dataMax bs' i sl := by
  have hblk : ∀ b < dataMax / 8,
      bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]? := by
    intro b hb
    apply heq
    · unfold slotBlocksOff; omega
    · unfold slotBlocksOff slotBase slotBytesNat ceilDiv8
      rw [Nat.add_mul, Nat.one_mul]; omega
  exact
    { blocks01 := fun b hb => by rw [hblk b hb]; exact hwf.blocks01 b hb
      freeClean := fun hf b hb => by rw [hblk b hb]; exact hwf.freeClean hf b hb
      reachBound := hwf.reachBound
      headBound := hwf.headBound
      zeroBound := hwf.zeroBound
      totalBound := hwf.totalBound
      tailClean := fun hne b hge hb => by rw [hblk b hb]; exact hwf.tailClean hne b hge hb
      keyCanon := hwf.keyCanon }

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
  refine
    { keyEq := hm.keyEq
      keyCanon := hm.keyCanon
      phaseMatch := hm.phaseMatch
      deadlineEq := hm.deadlineEq
      firstEq := hm.firstEq
      timeoutEq := hm.timeoutEq
      lastWitness := hm.lastWitness
      gathering := fun hg => ?_ }
  obtain ⟨htot, hreach, hfrags, hblks, hdat, hecn, hecn9, hhd0, hzero⟩ := hm.gathering hg
  refine ⟨htot, hreach, hfrags, ?_, ?_, hecn, hecn9, hhd0, ?_⟩
  · intro b hb; rw [hblk b hb]; exact hblks b hb
  · intro pos hcov
    obtain ⟨f, hf, hfs, hfe⟩ := hcov
    have hpos_lt : pos < dataMax := by
      have := (hfrags f hf).2.2.1; omega
    obtain ⟨f', hf', u, hu, hfb⟩ := hdat pos ⟨f, hf, hfs, hfe⟩
    exact ⟨f', hf', u, by rw [hdata pos hpos_lt]; exact hu, hfb⟩
  · intro z hz
    obtain ⟨hpos, hle128, hlg, hhdr⟩ := hzero z hz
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

private theorem new_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaw : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (count data_max : Usize)
    (hdm : data_max.val ≤ 65472) (halign : data_max.val % 8 = 0) :
    ∀ (n : Nat) (k : Usize) (octets : Re) (bs : Slice U8),
      count.val - k.val ≤ n →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets = ok bs →
      count.val * slotBytesNat data_max.val ≤ bs.length →
      (∀ j < k.val, ∀ b < data_max.val / 8, bs.val[slotBlocksOff data_max.val j + b]? = some 0#u8) →
      ∃ octets' bs',
        reasm.Reassembly.new_loop mem count data_max octets k = ok octets' ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets' = ok bs' ∧
        bs'.length = bs.length ∧
        (∀ j < count.val, ∀ b < data_max.val / 8,
          bs'.val[slotBlocksOff data_max.val j + b]? = some 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro k octets bs hsub href _ hprev
    rw [reasm.Reassembly.new_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨octets, bs, by simp only [hnotlt, ↓reduceIte], href, rfl, ?_⟩
    intro j hj; exact hprev j (by omega)
  | succ n ih =>
    intro k octets bs hsub href hlen hprev
    rw [reasm.Reassembly.new_loop]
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
      obtain ⟨s1, idxBack, hidx, _, hs1l, hidxBack⟩ := slice_range_index_mut_ok bs blocks en
        (by rw [henv]; omega)
        (by rw [henv, hblocksv, hi4v, hi3v, hsbv, head_val, hi5v, hceil_eq]; unfold slotBase at hmul_eq; omega)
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
      obtain ⟨octets', bs', hloop, href', hlen', hclean⟩ :=
        ih k1 (backB bs1) bs1 (by rw [hk1v]; omega) hbs1_ref (by rw [hbs1_len]; exact hlen) hprev1
      refine ⟨octets', bs', ?_, href', by rw [hlen', hbs1_len], hclean⟩
      simp only [hlt, ↓reduceIte, hsb, hi3, hi4, hblocks, hi5, hen, hmutB, bind_ok]
      show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bs { start := blocks, «end» := en }) _) = _
      rw [hidx, bind_ok]
      show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s1 0#u8) _) = _
      rw [hfill, bind_ok, hk1, bind_ok]
      exact hloop
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨octets, bs, by simp only [hlt, ↓reduceIte], href, rfl, ?_⟩
      intro j hj; exact hprev j (by omega)

/-- `reasm.Reassembly.new` establishes `ReasmInv mem cfg r []` for any `cfg : HostConfig`
and any valid layout (`data_max ≤ 65472`, `data_max % 8 = 0`, slices large enough). -/
theorem reasm_new_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : ReasmSliceLaws mem)
    (octets : Re) (slots : Sl) (layout : memory.Layout)
    (hdm : layout.data_max.val ≤ 65472) (halign : layout.data_max.val % 8 = 0)
    (hs_cap : ∃ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots = ok ss0 ∧
      layout.slots.val ≤ ss0.length)
    (hb_cap : ∃ bs0, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets = ok bs0 ∧
      layout.slots.val * slotBytesNat layout.data_max.val ≤ bs0.length) :
    ∀ (cfg : HostConfig),
      ∃ r, reasm.Reassembly.new mem octets slots layout = ok r ∧
        ReasmInv mem cfg r [] ∧
        r.count = layout.slots ∧
        r.data_max = layout.data_max ∧
        r.holding = layout.slots := by
  intro cfg
  obtain ⟨ss0, hss0, hss0_len⟩ := hs_cap
  obtain ⟨bs0, hbs0, hbs0_len⟩ := hb_cap
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hlaws.1 slots ss0 hss0
  obtain ⟨s1, hfillS, hs1_len, hs1_val⟩ := slice_fill_slot_ok ss0 reasm.FREE
  have hs1_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS s1) = ok s1 :=
    hrefS s1 hs1_len
  obtain ⟨octets', bs', hloop, hbs'_ref, hbs'_len, hclean⟩ :=
    new_loop_spec mem hlaws.2 layout.slots layout.data_max hdm halign layout.slots.val
      0#usize octets bs0 (Nat.sub_le _ _) hbs0 hbs0_len (fun _ hj => by simp at hj)
  let r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { memory := octets'
      slots := backS s1
      count := layout.slots
      data_max := layout.data_max
      holding := layout.slots
      earliest := core.num.U64.MAX }
  have hfree_at : ∀ (i : Nat) (hi : i < s1.val.length), s1.val[i]'hi = reasm.FREE := by
    intro i hi
    simp only [hs1_val, List.getElem_replicate]
  have hfree_phase : reasm.FREE.phase = reasm.Phase.Free := by
    unfold reasm.FREE; rfl
  have hfree_reach : reasm.FREE.reach.val = 0 := by
    unfold reasm.FREE; rfl
  have hwf : ReasmWf mem r := by
    refine
      { laws := hlaws
        dataMaxBound := hdm
        dataMaxAligned := halign
        holdingBound := le_refl _
        memSlices := ⟨s1, bs', hs1_ref, hbs'_ref, by rw [hs1_len]; exact hss0_len,
          by rw [hbs'_len]; exact hbs0_len, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r] at hi
      have hfi : s1.val[i]'(by show i < s1.length; omega) = reasm.FREE := hfree_at i _
      rw [hfi]
      exact
        { blocks01 := fun b hb => Or.inl (hclean i hi b hb)
          freeClean := fun _ b hb => hclean i hi b hb
          reachBound := by rw [hfree_reach]; exact Nat.zero_le _
          headBound := fun hne => absurd hfree_phase hne
          zeroBound := fun hne => absurd hfree_phase hne
          totalBound := fun hne => absurd hfree_phase hne
          tailClean := fun hne => absurd hfree_phase hne
          keyCanon := fun hne => absurd hfree_phase hne }
    · intro i hi
      dsimp only [r] at hi
      have hfi : s1.val[i]'(by show i < s1.length; omega) = reasm.FREE := hfree_at i _
      rw [hfi, hfree_phase]
      constructor
      · intro h; cases h
      · intro h; change i = layout.slots.val at h; omega
    · intro i _ hi _ _ hact _
      dsimp only [r] at hi
      have hfi : s1.val[i]'(by show i < s1.length; omega) = reasm.FREE := hfree_at i _
      rw [hfi, hfree_phase] at hact
      cases hact
  refine ⟨r, ?_, ?_, rfl, rfl, rfl⟩
  · unfold reasm.Reassembly.new
    rw [hloop, hmutS, bind_ok]
    show (Std.bind (core.slice.Slice.fill reasm.Slot.Insts.CoreCloneClone ss0 reasm.FREE) _) = _
    rw [hfillS, bind_ok]
    simp only [bind_ok]
    rfl
  · refine
      { wf := hwf
        pairwise := List.Pairwise.nil
        matchSlices := fun ss bs hss hbs => ?_ }
    rw [hs1_ref, Result.ok.injEq] at hss; subst hss
    rw [hbs'_ref, Result.ok.injEq] at hbs; subst hbs
    refine ⟨?_, ?_, fun _ _ hmem => by cases hmem⟩
    · change core.num.U64.MAX.val = minWake (s1.val.take layout.slots.val) U64.max
      rw [u64_max_val]
      symm
      rw [minWake_eq_max_iff]
      intro sl hsl
      have hsl' := List.mem_of_mem_take hsl
      rw [hs1_val, List.mem_replicate] at hsl'
      rw [hsl'.2, hfree_phase]
      rfl
    · intro i _ hilen hact
      rw [hfree_at i hilen, hfree_phase] at hact
      cases hact

/-! ### `slot`, `expired`, and `wake` -/

theorem reasm_slot_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length),
        reasm.Reassembly.slot mem r idx = ok (ss.val[idx.val]'h) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hlt : idx.val < ss.length := by omega
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hlt
  refine ⟨by simpa [Slice.length] using hlt, ?_⟩
  unfold reasm.Reassembly.slot
  rw [hss, bind_ok, hsl, hslv]

theorem reasm_expired_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize) (now : U64)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (b : Bool),
        let sl := ss.val[idx.val]'h
        reasm.Reassembly.expired mem r idx now = ok b ∧
        (b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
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

theorem reasm_expired_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (h : idx.val < ss.val.length) (b : Bool),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      let sl := ss.val[idx.val]'h
      reasm.Reassembly.expired mem r idx now = ok b ∧
      (b = true ↔ sl.phase.isActive = true ∧ sl.first.val + sl.timeout_ms.val ≤ now.val) ∧
      (b = true → ∃ q, (keyOf sl.key, q) ∈ qr ∧
        SlotMatches cfg r.data_max.val bs idx.val sl (keyOf sl.key) q ∧
        q.first + timeout cfg (keyOf sl.key) ≤ now.val ∧
        r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, _⟩ := hinv.wf.memSlices
  obtain ⟨h, b, hexp, hbiff⟩ := reasm_expired_wf_spec mem r idx now hinv.wf hidx ss hss
  obtain ⟨hearl, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, h, b, hss, hbs, hexp, hbiff, ?_⟩
  intro hb
  obtain ⟨hact, hle⟩ := hbiff.mp hb
  obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hidx h hact
  have hdl := hm.deadlineEq
  have hto : q.first + timeout cfg (keyOf (ss.val[idx.val]'h).key) ≤ now.val := by
    rw [← hm.firstEq, ← hm.timeoutEq]; exact hle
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
  exact ⟨q, hmem, hm, hto, hearl_le⟩

/-- `reasm.Reassembly.wake` returns `r.earliest`, with `qr = [] ↔ r.earliest.val = U64.max`
and every expired slot bounding `r.earliest.val ≤ now.val`. -/
theorem reasm_wake_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) :
    reasm.Reassembly.wake mem r = ok r.earliest ∧
    (qr = [] ↔ r.earliest.val = U64.max) ∧
    (∀ (i : Usize) (now : U64), i.val < r.count.val →
      reasm.Reassembly.expired mem r i now = ok true →
      r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, _⟩ := hinv.wf.memSlices
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨rfl, ?_, ?_⟩
  · rw [hearl, minWake_eq_max_iff]
    constructor
    · intro hnil sl hsl
      rw [List.mem_iff_getElem] at hsl
      obtain ⟨i, hi, rfl⟩ := hsl
      have hilen : i < ss.val.length := by rw [List.length_take] at hi; omega
      have hicnt : i < r.count.val := by rw [List.length_take] at hi; omega
      rw [List.getElem_take]
      cases hact : (ss.val[i]'hilen).phase.isActive with
      | false => rfl
      | true =>
        obtain ⟨_, hmem, _⟩ := hact_qr i hicnt hilen hact
        rw [hnil] at hmem; cases hmem
    · intro hall
      cases hqr : qr with
      | nil => rfl
      | cons e rest =>
        have hmem : e ∈ qr := by rw [hqr]; exact List.mem_cons_self
        obtain ⟨i, hicnt, hilen, hact, _⟩ := hqr_act e.1 e.2 hmem
        have htl : i < (ss.val.take r.count.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hcnt; omega
        have hmem_take : ss.val[i]'hilen ∈ ss.val.take r.count.val := by
          have heq : (ss.val.take r.count.val)[i]'htl = ss.val[i]'hilen := List.getElem_take
          rw [← heq]; exact List.getElem_mem htl
        have hf := hall _ hmem_take
        rw [hact] at hf; cases hf
  · intro i now hi hexp
    obtain ⟨_, _, _, b, _, _, hexp', _, htrue⟩ := reasm_expired_spec mem cfg r qr i now hinv hi
    rw [hexp, Result.ok.injEq] at hexp'
    subst hexp'
    obtain ⟨_, _, _, _, hle⟩ := htrue rfl
    exact hle

/-! ### `find` and `first_free` -/

private theorem find_loop_spec (count : Usize) (key : reasm.Key) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, reasm.Reassembly.find_loop count key slots k = ok idx ∧
        k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
        (∀ j, k.val ≤ j → j < idx.val →
          ∀ (hj : j < slots.val.length),
            (slots.val[j]'hj).phase.isActive = true → (slots.val[j]'hj).key ≠ key) ∧
        (idx.val < count.val →
          ∃ (h : idx.val < slots.val.length),
            (slots.val[idx.val]'h).phase.isActive = true ∧
            (slots.val[idx.val]'h).key = key) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    rw [reasm.Reassembly.find_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨count, by simp only [hnotlt, ↓reduceIte], hk_le, le_refl _, ?_, fun h => by omega⟩
    intro j hj1 hj2; omega
  | succ n ih =>
    intro k hk_le hk
    rw [reasm.Reassembly.find_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      obtain ⟨b, hb, hbiff⟩ := same_key_spec sl.key key
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hstep : (if k < count then do
            let slot ← Slice.index_usize slots k
            let used ← match slot.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let b0 ← reasm.same_key slot.key key
            if used && b0 then ok k else do
              let at2 ← k + 1#usize
              reasm.Reassembly.find_loop count key slots at2
          else ok count) =
          (if sl.phase.isActive && b then ok k else do
            let at2 ← k + 1#usize
            reasm.Reassembly.find_loop count key slots at2) := by
        simp only [hlt, ↓reduceIte, hsl, bind_ok]
        rw [hphase, bind_ok, hb, bind_ok]
      by_cases hhit : (sl.phase.isActive && b) = true
      · obtain ⟨hact, hbe⟩ := Bool.and_eq_true _ _ |>.mp hhit
        refine ⟨k, ?_, le_refl _, by omega, fun j h1 h2 => by omega, fun _ => ?_⟩
        · refine hstep.trans ?_; simp only [hhit, ↓reduceIte]
        · exact ⟨hksl', by rw [← hslv]; exact hact, by rw [← hslv]; exact hbiff.mp hbe⟩
      · have hhit_f : (sl.phase.isActive && b) = false := Bool.eq_false_iff.mpr hhit
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, ?_, by omega, h2, ?_, hfound⟩
        · refine hstep.trans ?_; simp only [hhit_f, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hidx]
        · intro j hj1 hj2 hjl hact heqk
          by_cases hjk : j = k.val
          · subst hjk
            apply hhit
            rw [Bool.and_eq_true]
            exact ⟨by rw [hslv]; exact hact, hbiff.mpr (by rw [hslv]; exact heqk)⟩
          · exact hprev j (by rw [hk1v]; omega) hj2 hjl hact heqk
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨count, by simp only [hlt, ↓reduceIte], hk_le, le_refl _, fun j h1 h2 => by omega,
        fun h => by omega⟩

theorem reasm_find_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (key : reasm.Key)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, reasm.Reassembly.find mem r key = ok idx ∧
        idx.val ≤ r.count.val ∧
        (idx.val < r.count.val →
          ∃ (h : idx.val < ss.val.length),
            (ss.val[idx.val]'h).phase.isActive = true ∧
            (ss.val[idx.val]'h).key = key) ∧
        (idx = r.count →
          ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
            (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    find_loop_spec r.count key ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.find
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl hact
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl hact

theorem reasm_find_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      reasm.Reassembly.find mem r key = ok idx ∧
      idx.val ≤ r.count.val ∧
      (idx.val < r.count.val →
        ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly),
          (ss.val[idx.val]'h).phase.isActive = true ∧
          (ss.val[idx.val]'h).key = key ∧
          (keyOf key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q) ∧
      (idx = r.count → ∀ q, (keyOf key, q) ∉ qr) := by
  obtain ⟨ss, bs, hss, hbs, _⟩ := hinv.wf.memSlices
  obtain ⟨idx, hfind, hle, hfound, hmiss⟩ := reasm_find_wf_spec mem r key hinv.wf ss hss
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, idx, hss, hbs, hfind, hle, ?_, ?_⟩
  · intro hlt
    obtain ⟨h, hact, hkeq⟩ := hfound hlt
    obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hlt h hact
    rw [hkeq] at hmem hm
    exact ⟨h, q, hact, hkeq, hmem, hm⟩
  · intro heq q hmem
    obtain ⟨j, hjcnt, hjlen, hact, hm⟩ := hqr_act (keyOf key) q hmem
    have hkeq : (ss.val[j]'hjlen).key = key :=
      keyOf_inj hm.keyCanon hcanon hm.keyEq.symm
    exact hmiss heq j hjcnt hjlen hact hkeq

private theorem first_free_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, reasm.Reassembly.first_free_loop count slots k = ok idx ∧
        k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
        (∀ j, k.val ≤ j → j < idx.val →
          ∀ (hj : j < slots.val.length), (slots.val[j]'hj).phase ≠ .Free) ∧
        (idx.val < count.val →
          ∃ (h : idx.val < slots.val.length), (slots.val[idx.val]'h).phase = .Free) := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    rw [reasm.Reassembly.first_free_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    refine ⟨count, by simp only [hnotlt, ↓reduceIte], hk_le, le_refl _,
      fun j h1 h2 => by omega, fun h => by omega⟩
  | succ n ih =>
    intro k hk_le hk
    rw [reasm.Reassembly.first_free_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      simp only [hlt, ↓reduceIte, hsl, bind_ok]
      cases hph : sl.phase with
      | Free =>
        refine ⟨k, by simp only [bind_ok, ↓reduceIte], le_refl _, by omega,
          fun j h1 h2 => by omega, fun _ => ⟨hksl', by rw [← hslv, hph]⟩⟩
      | Gathering =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
      | Abandoned =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
      | Held =>
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hidx, h1, h2, hprev, hfound⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        refine ⟨idx, by simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hidx],
          by omega, h2, ?_, hfound⟩
        intro j hj1 hj2 hjl hfr
        by_cases hjk : j = k.val
        · subst hjk; rw [← hslv, hph] at hfr; cases hfr
        · exact hprev j (by rw [hk1v]; omega) hj2 hjl hfr
    · have hge : count.val ≤ k.val := by scalar_tac
      refine ⟨count, by simp only [hlt, ↓reduceIte], hk_le, le_refl _,
        fun j h1 h2 => by omega, fun h => by omega⟩

theorem reasm_first_free_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, reasm.Reassembly.first_free mem r = ok idx ∧
        idx.val ≤ r.count.val ∧
        (idx.val < r.count.val →
          ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Free) ∧
        (idx = r.count →
          ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
            (ss.val[j]'hj).phase ≠ .Free) := by
  intro ss hss
  obtain ⟨ss0, _, hss0, _, hcnt, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hidx, _, hle, hprev, hfound⟩ :=
    first_free_loop_spec r.count ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  refine ⟨idx, ?_, hle, hfound, ?_⟩
  · unfold reasm.Reassembly.first_free
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl

/-! ### `open` -/

theorem reasm_open_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (key : reasm.Key) (now timeout_ms deadline : U64)
    (hdlEq : core.num.U64.saturating_add now timeout_ms = deadline)
    (hwf : ReasmWf mem r) (hcanon : KeyCanonical key)
    (hfresh : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.memory = r.memory ∧
      ReasmWf mem r' ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧
        r'.earliest.val = min r.earliest.val (slotWake deadline) ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          (∃ h : idx.val < ss.val.length, (ss.val[idx.val]'h).phase = .Free) ∧
          ss'.length = ss.length ∧
          ss'.val = ss.val.set idx.val
            { phase := .Gathering, key := key, deadline := deadline, first := now,
              timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8 }) := by
  unfold reasm.Reassembly.open
  simp only [lift, bind_ok, hdlEq]
  by_cases hdm0 : r.data_max = 0#usize
  · refine ⟨r.count, r, by simp only [hdm0, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, hwf,
      fun _ => ⟨rfl, fun hpos => by exfalso; have : r.data_max.val = 0 := by rw [hdm0]; rfl
                                    omega⟩, fun h => by omega⟩
  · have hdm_pos : 0 < r.data_max.val := by
      have : r.data_max.val ≠ 0 := fun e => hdm0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
    obtain ⟨idx, hff, hidx_le, hfree, hall⟩ := reasm_first_free_spec mem r hwf ss hss
    simp only [hdm0, ↓reduceIte, hff, bind_ok]
    by_cases hfull : idx = r.count
    · refine ⟨r.count, r, by simp only [hfull, ↓reduceIte], le_refl _, rfl, rfl, rfl, rfl, hwf,
        fun _ => ⟨rfl, fun _ ss' hss' j hj hjl => ?_⟩, fun h => by omega⟩
      rw [hss, Result.ok.injEq] at hss'; subst hss'
      exact hall hfull j hj hjl
    · have hidx_lt : idx.val < r.count.val := by
        have : idx.val ≠ r.count.val := fun e => hfull (UScalar.eq_of_val_eq e)
        omega
      have hidx_sl : idx.val < ss.length := by omega
      obtain ⟨hidx_vl, hidx_free⟩ := hfree hidx_lt
      obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
      obtain ⟨_, idxBack, hidxMut, _, hidxBack⟩ := slice_index_mut_ok ss idx hidx_sl
      let newSlot : reasm.Slot :=
        { phase := .Gathering, key := key, deadline := deadline, first := now,
          timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
          total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
          cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
          zero_quote := Array.repeat 8#usize 0#u8 }
      let ss' := ss.set idx newSlot
      have hss'_val : ss'.val = ss.val.set idx.val newSlot := Slice.set_val_eq ss idx newSlot
      have hss'_len : ss'.length = ss.length := by
        simp only [Slice.length, hss'_val, List.length_set]
      have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
        hrefS ss' hss'_len
      have hwake_ex : ∃ w : U64,
          (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) = ok w ∧
          w.val = slotWake deadline := by
        by_cases hdm : deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let earliest' : U64 := if w < r.earliest then w else r.earliest
      have hearl_val : earliest'.val = min r.earliest.val (slotWake deadline) := by
        dsimp only [earliest']
        split_ifs with hltw
        · have : w.val < r.earliest.val := by scalar_tac
          rw [hwv] at this ⊢; omega
        · have : r.earliest.val ≤ w.val := by scalar_tac
          rw [hwv] at this; omega
      let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
        { r with slots := backS ss', earliest := earliest' }
      have hopen_eq : (do
          let (s, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
          let (_, index_mut_back) ← Slice.index_mut_usize s idx
          let wake ← if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline
          if wake < r.earliest then
            ok (idx, { r with slots := as_mut_back (index_mut_back newSlot), earliest := wake })
          else
            ok (idx, { r with slots := as_mut_back (index_mut_back newSlot) })) = ok (idx, r') := by
        rw [hmutS, bind_ok]
        show (Std.bind (Slice.index_mut_usize ss idx) _) = _
        rw [hidxMut, bind_ok]
        show (Std.bind (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) _) = _
        rw [hw, bind_ok, hidxBack]
        dsimp only [ss', r', earliest']
        split_ifs <;> rfl
      have hwf' : ReasmWf mem r' := by
        refine
          { laws := hwf.laws
            dataMaxBound := hwf.dataMaxBound
            dataMaxAligned := hwf.dataMaxAligned
            holdingBound := hwf.holdingBound
            memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
        · intro i hi
          dsimp only [r'] at hi
          have hil' : i < ss'.val.length := by show i < ss'.length; omega
          rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hwas := hswfs idx.val hidx_lt
            have hfc := hwas.freeClean hidx_free
            exact
              { blocks01 := hwas.blocks01
                freeClean := fun h => nomatch h
                reachBound := Nat.zero_le _
                headBound := fun _ => Nat.zero_le _
                zeroBound := fun _ => le_refl _
                totalBound := fun _ => Or.inl rfl
                tailClean := fun _ b _ hb => hfc b hb
                keyCanon := fun _ => hcanon }
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hswfs i hi
        · intro i hi
          dsimp only [r'] at hi
          have hil' : i < ss'.val.length := by show i < ss'.length; omega
          rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hnh : ¬ (idx.val = r.holding.val) := by
              intro hh
              have := (hheld idx.val hidx_lt).mpr hh
              rw [hidx_free] at this; cases this
            exact ⟨(fun h => nomatch h), fun h => absurd h hnh⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hheld i hi
        · intro i j hi hj hne hacti hactj
          dsimp only [r'] at hi hj
          have hili : i < ss'.val.length := by show i < ss'.length; omega
          have hilj : j < ss'.val.length := by show j < ss'.length; omega
          have hget : ∀ k (hk : k < ss'.val.length),
              ss'.val[k]'hk = (ss.val.set idx.val newSlot)[k]'(by rw [← hss'_val]; exact hk) := by
            intro k hk; simp only [hss'_val]
          rw [hget i hili] at hacti ⊢
          rw [hget j hilj] at hactj ⊢
          by_cases hiidx : i = idx.val
          · subst hiidx
            have hjne : j ≠ idx.val := Ne.symm hne
            rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
            rw [List.getElem_set_self]
            exact Ne.symm (hfresh ss hss j hj (by show j < ss.length; omega) hactj)
          · by_cases hjidx : j = idx.val
            · subst hjidx
              rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
              rw [List.getElem_set_self]
              exact hfresh ss hss i hi (by show i < ss.length; omega) hacti
            · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
              rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
              exact huniq i j hi hj hne hacti hactj
      refine ⟨idx, r', ?_, hidx_le, rfl, rfl, rfl, rfl, hwf', fun h => absurd h hfull, ?_⟩
      · simp only [hfull, ↓reduceIte]
        exact hopen_eq
      · intro _
        refine ⟨hdm_pos, hearl_val, ?_⟩
        intro ss1 ss1' h1 h1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
        exact ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hss'_val⟩

/-- When every slot of the table is in use and none is held, the entries of the RFC table are at least as many
as the slots: the active slots have distinct keys, each the key of an entry. -/
theorem reasm_all_used_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) (hhold : r.holding = r.count)
    (hused : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free) :
    r.count.val ≤ qr.length := by
  obtain ⟨ss, bs, hss, hbs, hcnt, _, hswfs, hheld, huniq⟩ := hinv.wf.memSlices
  obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  have hvl : ∀ j, j < r.count.val → j < ss.val.length := by
    intro j hj; simp only [Slice.length] at hcnt; omega
  have hactive : ∀ j (hj : j < r.count.val), (ss.val[j]'(hvl j hj)).phase.isActive = true := by
    intro j hj
    have hnf := hused ss hss j hj (hvl j hj)
    have hnh : (ss.val[j]'(hvl j hj)).phase ≠ .Held := by
      intro hh
      have := (hheld j hj).mp hh
      rw [hhold] at this; omega
    cases hp : (ss.val[j]'(hvl j hj)).phase with
    | Free => exact absurd hp hnf
    | Held => exact absurd hp hnh
    | Gathering => rfl
    | Abandoned => rfl
  let L : List FictionetSpec.Ip.Host.Key :=
    (List.range r.count.val).attach.map (fun j => keyOf (ss.val[j.1]'(hvl j.1 (List.mem_range.mp j.2))).key)
  have hLlen : L.length = r.count.val := by simp [L]
  have hLsub : L ⊆ qr.map Prod.fst := by
    intro x hx
    simp only [L, List.mem_map, List.mem_attach, true_and] at hx
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    have hjl := List.mem_range.mp hj
    obtain ⟨q0, hm, _⟩ := hact_qr j hjl (hvl j hjl) (hactive j hjl)
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.1 < r.count.val := by have := i.2; omega
    have hj : j.1 < r.count.val := by have := j.2; omega
    simp only [L, List.get_eq_getElem, List.getElem_map, List.getElem_attach, List.getElem_range] at hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hk := keyOf_inj
      ((hswfs i.1 hi).keyCanon (hused ss hss i.1 hi (hvl i.1 hi)))
      ((hswfs j.1 hj).keyCanon (hused ss hss j.1 hj (hvl j.1 hj))) hij
    exact huniq i.1 j.1 hi hj hne' (hactive i.1 hi) (hactive j.1 hj) hk
  have hsub : L.Subperm (qr.map Prod.fst) := List.subperm_of_subset hLnd hLsub
  have := hsub.length_le
  simp only [List.length_map] at this
  omega

/-- `reasm.Reassembly.open` under `ReasmInv`: when a slot is allocated (`idx < r.count`),
establishes `ReasmInv` with a fresh empty gathering entry for `(keyOf key, now)`. -/
theorem reasm_open_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr)
    (hto : timeout_ms.val = timeout cfg (keyOf key)) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r') ∧
      idx.val ≤ r.count.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      (idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)) ∧
      (idx.val < r.count.val →
        0 < r.data_max.val ∧
        ReasmInv mem cfg r'
          (qr ++ [(keyOf key, { first := now.val, fragments := [], last := none, zero := none, abandoned := false })])) := by
  obtain ⟨deadline, hdlEq⟩ : ∃ d, core.num.U64.saturating_add now timeout_ms = d := ⟨_, rfl⟩
  have hfresh_wf : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key := by
    intro ss hss j hj hjl hact heq
    obtain ⟨ss0, bs, hss0, hbs, _⟩ := hinv.wf.memSlices
    rw [hss, Result.ok.injEq] at hss0; subst hss0
    obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
    obtain ⟨q, hmem, _⟩ := hact_qr j hj hjl hact
    rw [heq] at hmem
    exact hfresh q hmem
  obtain ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hmem', hwf', hfull, hroom⟩ :=
    reasm_open_wf_spec mem r key now timeout_ms deadline hdlEq hinv.wf hcanon hfresh_wf
  refine ⟨idx, r', hopen, hle, hcnt', hdm', hhold', hfull, ?_⟩
  intro hlt
  obtain ⟨hdm_pos, hearl', hss_eq⟩ := hroom hlt
  obtain ⟨ss, bs, hss, hbs, hcnt, _, hswfs, _, _⟩ := hinv.wf.memSlices
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hss'_val⟩ := hss_eq ss ss' hss hss'
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let newQ : FictionetSpec.Ip.Host.Reassembly :=
    { first := now.val, fragments := [], last := none, zero := none, abandoned := false }
  let newSlot : reasm.Slot :=
    { phase := .Gathering, key := key, deadline := deadline, first := now,
      timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
      total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
      cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
      zero_quote := Array.repeat 8#usize 0#u8 }
  have hwas_inact : (ss.val[idx.val]'hidx_vl).phase.isActive = false := by
    rw [hidx_free]; rfl
  have htake_set : ss'.val.take r.count.val = (ss.val.take r.count.val).set idx.val newSlot := by
    rw [hss'_val, list_take_set]
  have hearl_eq' : r'.earliest.val = minWake (ss'.val.take r'.count.val) := by
    rw [hcnt', hearl', hearl, htake_set]
    have hlt_take : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have hinact_take : ((ss.val.take r.count.val)[idx.val]'hlt_take).phase.isActive = false := by
      rw [List.getElem_take]; exact hwas_inact
    symm
    exact minWake_set_from_inactive _ idx.val newSlot hlt_take hinact_take rfl
  have hnew_match : SlotMatches cfg r.data_max.val bs idx.val newSlot (keyOf key) newQ := by
    have hclean_idx := (hswfs idx.val hlt).freeClean hidx_free
    refine
      { keyEq := rfl
        keyCanon := hcanon
        phaseMatch := Or.inl ⟨rfl, rfl⟩
        deadlineEq := by
          dsimp only [newSlot]; rw [← hdlEq, core.num.U64.saturating_add_val_eq, hto]; simp; rfl
        firstEq := rfl
        timeoutEq := hto
        lastWitness := fun _ _ h => nomatch h
        gathering := fun _ => ?_ }
    refine ⟨Or.inl ⟨rfl, rfl⟩, (by change (0#usize).val = 0; scalar_tac), (fun _ h => nomatch h), ?_, ?_,
      (by change (0#u8).val = 0; scalar_tac),
      (by change ((0#u8).val &&& 9) ≠ 9; rw [show (0#u8).val = 0 by scalar_tac]; decide),
      ⟨fun _ => rfl, fun _ => (by change (0#usize).val = 0; scalar_tac)⟩, fun _ h => nomatch h⟩
    · intro b hb
      rw [hclean_idx b hb]
      simp only [newQ, Option.some.injEq, List.not_mem_nil, false_and, exists_false, iff_false]
      exact u8_zero_ne_one
    · intro _ ⟨_, hf, _⟩; cases hf
  refine ⟨hdm_pos,
    { wf := hwf'
      pairwise := pairwise_append_fresh hinv.pairwise (keyOf key) newQ hfresh
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }⟩
  rw [hss', Result.ok.injEq] at hss1; subst hss1
  rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
  refine ⟨hearl_eq', ?_, ?_⟩
  · intro i hi hilen hact
    have hget : ss'.val[i]'hilen = (ss.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hilen) := by
      generalize hL : ss'.val = L at hilen hss'_val ⊢; subst hss'_val; rfl
    rw [hget] at hact ⊢
    by_cases heq : i = idx.val
    · subst heq
      rw [List.getElem_set_self]
      exact ⟨newQ, List.mem_append_right _ List.mem_cons_self, by rw [hdm']; exact hnew_match⟩
    · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
      obtain ⟨q, hmem, hm⟩ := hact_qr i (by rw [← hcnt']; exact hi) (by show i < ss.length; have : i < ss'.length := hilen; omega) hact
      exact ⟨q, List.mem_append_left _ hmem, by rw [hdm']; exact hm⟩
  · intro k q hmem
    rcases List.mem_append.mp hmem with hmem_old | hmem_new
    · obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem_old
      have hine : i ≠ idx.val := by
        intro heq; subst heq
        rw [hwas_inact] at hact; cases hact
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, by rw [hcnt']; exact hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']; exact hm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem_new
      obtain ⟨rfl, rfl⟩ := hmem_new
      have hilen' : idx.val < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨idx.val, by rw [hcnt']; exact hlt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_self]; rfl
      · simp only [hss'_val, List.getElem_set_self, hdm']; exact hnew_match

/-! ### `recount` -/

private theorem recount_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize) (acc : U64), count.val - k.val ≤ n →
      ∃ e : U64, reasm.Reassembly.recount_loop count slots acc k = ok e ∧
        e.val = minWake ((slots.val.take count.val).drop k.val) acc.val := by
  intro n
  induction n with
  | zero =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    have hnil : (slots.val.take count.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    refine ⟨acc, by simp only [hnotlt, ↓reduceIte], by rw [hnil]; rfl⟩
  | succ n ih =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hkl : k.val < (slots.val.take count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; omega
      have hdrop : (slots.val.take count.val).drop k.val =
          slots.val[k.val]'(by simpa [Slice.length] using hksl) ::
            (slots.val.take count.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hwake_ex : ∃ w : U64,
          (if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline) = ok w ∧
          w.val = slotWake sl.deadline := by
        by_cases hdm : sl.deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨sl.deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : sl.deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let acc1 : U64 := if sl.phase.isActive && (w < acc) then w else acc
      have hacc1_eq : (if sl.phase.isActive && (w < acc) then ok w else ok acc) = ok acc1 := by
        dsimp only [acc1]; split_ifs <;> rfl
      have hacc1_val : acc1.val =
          if sl.phase.isActive && slotWake sl.deadline < acc.val then slotWake sl.deadline else acc.val := by
        dsimp only [acc1]
        cases hact : sl.phase.isActive
        · simp
        · simp only [Bool.true_and, decide_eq_true_eq]
          by_cases hltw : w < acc
          · have hltw' : slotWake sl.deadline < acc.val := by rw [← hwv]; scalar_tac
            simp only [hltw, hltw', ↓reduceIte, hwv]
          · have hgew' : ¬ (slotWake sl.deadline < acc.val) := by rw [← hwv]; scalar_tac
            simp only [hltw, hgew', ↓reduceIte]
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
      obtain ⟨e, he, hev⟩ := ih k1 acc1 (by rw [hk1v]; omega)
      refine ⟨e, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hsl, bind_ok]
        have hstep_b : (do
            let used ← match sl.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let wake ← if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline
            let acc' ← if used && (wake < acc) then ok wake else ok acc
            let k' ← k + 1#usize
            reasm.Reassembly.recount_loop count slots acc' k') = ok e := by
          rw [hphase, bind_ok, hw, bind_ok, hacc1_eq, bind_ok, hk1, bind_ok, he]
        exact hstep_b
      · rw [hev, hk1v, hdrop]
        unfold minWake
        simp only [List.foldl_cons, ← hslv, hacc1_val]
    · have hge : count.val ≤ k.val := by scalar_tac
      have hnil : (slots.val.take count.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
      refine ⟨acc, by simp only [hlt, ↓reduceIte], by rw [hnil]; rfl⟩

theorem reasm_recount_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt : r.count.val ≤ ss.length) :
    ∃ e : U64,
      reasm.Reassembly.recount mem r = ok { r with earliest := e } ∧
      e.val = minWake (ss.val.take r.count.val) := by
  obtain ⟨e, he, hev⟩ := recount_loop_spec r.count ss hcnt r.count.val 0#usize core.num.U64.MAX
    (Nat.sub_le _ _)
  refine ⟨e, ?_, ?_⟩
  · unfold reasm.Reassembly.recount
    rw [hss, bind_ok, he, bind_ok]
  · rw [hev, u64_max_val]
    rw [show (0#usize).val = 0 by scalar_tac, List.drop_zero]

/-! ### `free` -/

/-- Structural specification of `reasm.Reassembly.free`. Allows `r.holding ≠ idx`
(including when `release` has already reset `holding := count` on a `Held` slot). -/
theorem reasm_free_wf_exc_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key)) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        r'.earliest.val = minWake (ss'.val.take r'.count.val) ∧
        ss'.length = ss.length ∧
        bs'.length = bs.length ∧
        (∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Free }) ∧
        (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
          p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hslices
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  have hsl_wf : SlotWfNT r.data_max.val bs idx.val sl := by rw [hslv]; exact (hswfs idx.val hidx).1
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat
    rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  have hmem_step : ∃ (mem' : Re) (bs' : Slice U8),
      (if sl.reach > 0#usize then do
          let i ← reasm.Reassembly.base mem r idx
          let i1 ← i + reasm.HEAD
          let blocks ← i1 + r.data_max
          let i2 ← core.num.Usize.div_ceil sl.reach 8#usize
          let «end» ← blocks + i2
          let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
          let (s3, index_mut_back) ←
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
              { start := blocks, «end» }
          let s4 ← core.slice.Slice.fill core.clone.CloneU8 s3 0#u8
          ok (as_mut_back (index_mut_back s4))
        else ok r.memory) = ok mem' ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref mem' = ok bs' ∧
      bs'.length = bs.length ∧
      (∀ b < r.data_max.val / 8, bs'.val[slotBlocksOff r.data_max.val idx.val + b]? = some 0#u8) ∧
      (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
        p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
    by_cases hrpos : sl.reach > 0#usize
    · have hreach_le : sl.reach.val ≤ r.data_max.val := hsl_wf.reachBound
      have hceil_r_le : ceilDiv8 sl.reach.val ≤ r.data_max.val / 8 := by unfold ceilDiv8; omega
      obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
      obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i1 r.data_max (by rw [hi1v, hbiv, head_val]; omega)
      obtain ⟨i2, hi2, hi2v⟩ := ceilDiv8_spec sl.reach
      obtain ⟨en, hen, henv⟩ := usize_add_ok blocks i2 (by rw [hblocksv, hi1v, hbiv, head_val, hi2v]; omega)
      obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hlaws.2 r.memory bs hbs
      obtain ⟨s3, idxBack, hidxm, _, hs3l, hidxBack⟩ := slice_range_index_mut_ok bs blocks en
        (by rw [henv]; omega)
        (by rw [henv, hblocksv, hi1v, hbiv, head_val, hi2v]; omega)
      obtain ⟨s4, hfill, hs4l, hs4v⟩ := slice_fill_u8_ok s3 0#u8
      let bs' := idxBack s4
      have hbs'_eq : bs' = bs.setSlice! blocks.val s4.val := hidxBack s4
      have hbs'_len : bs'.length = bs.length := by
        simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
      have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
        hrefB bs' hbs'_len
      have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
        unfold slotBlocksOff; rw [hblocksv, hi1v, hbiv, head_val]
      have hs4_vlen : s4.val.length = ceilDiv8 sl.reach.val := by
        show s4.length = ceilDiv8 sl.reach.val
        rw [hs4l, hs3l, henv, hi2v]; omega
      refine ⟨backB bs', bs', ?_, hbs'_ref, hbs'_len, ?_, ?_⟩
      · simp only [hrpos, ↓reduceIte, hbi, hi1, hblocks, hi2, hen, hmutB, bind_ok]
        show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs
          { start := blocks, «end» := en }) _) = _
        rw [hidxm, bind_ok]
        show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s3 0#u8) _) = _
        rw [hfill, bind_ok]
      · intro b hb
        rw [hbs'_eq, Slice.setSlice!_val]
        by_cases hblt : b < ceilDiv8 sl.reach.val
        · have hmid : blocks.val ≤ slotBlocksOff r.data_max.val idx.val + b ∧
              slotBlocksOff r.data_max.val idx.val + b - blocks.val < s4.val.length ∧
              slotBlocksOff r.data_max.val idx.val + b < bs.val.length := by
            simp only [Slice.length] at hsb_bound
            rw [hblocksv', hs4_vlen]; unfold slotBlocksOff; omega
          rw [List.setSlice!_getElem?_middle bs.val s4.val blocks.val _ hmid, hs4v,
              List.getElem?_replicate]
          have : slotBlocksOff r.data_max.val idx.val + b - blocks.val < s3.length := by
            rw [hs3l, henv, hi2v, hblocksv']; omega
          simp only [this, ↓reduceIte]
        · rw [List.setSlice!_getElem?_suffix bs.val s4.val blocks.val _ (by rw [hblocksv', hs4_vlen]; omega)]
          by_cases hfr : sl.phase = .Free
          · exact hsl_wf.freeClean hfr b hb
          · exact hsl_wf.tailClean hfr b (by omega) hb
      · intro j hjne p hp1 hp2
        rw [hbs'_eq]
        exact setSlice_preserves_other_slot hjne
          (by rw [hblocksv']; unfold slotBlocksOff; omega)
          (by rw [hblocksv', hs4_vlen]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega)
          p hp1 hp2
    · have hr0 : sl.reach.val = 0 := by scalar_tac
      have hceil0 : ceilDiv8 sl.reach.val = 0 := by rw [hr0]; rfl
      refine ⟨r.memory, bs, by simp only [hrpos, ↓reduceIte], hbs, rfl, ?_, fun _ _ _ _ _ => rfl⟩
      intro b hb
      by_cases hfr : sl.phase = .Free
      · exact hsl_wf.freeClean hfr b hb
      · exact hsl_wf.tailClean hfr b (by rw [hceil0]; exact Nat.zero_le _) hb
  obtain ⟨mem', bs', hmem_ok, hbs'_ref, hbs'_len, hclean_idx, hother_mem⟩ := hmem_step
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hlaws.1 r.slots ss hss
  obtain ⟨sl2, idxBackS, hidxMutS, hsl2v, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let freeSl : reasm.Slot := { sl2 with phase := .Free }
  let ss' := ss.set idx freeSl
  have hss'_val : ss'.val = ss.val.set idx.val freeSl := Slice.set_val_eq ss idx freeSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let rMid : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with memory := mem', slots := backS ss' }
  obtain ⟨e, hrec, hev⟩ := reasm_recount_spec mem rMid ss' hss'_ref (by rw [hss'_len]; exact hcnt)
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { rMid with earliest := e }
  have hfree_ok : reasm.Reassembly.free mem r idx = ok r' := by
    unfold reasm.Reassembly.free
    simp only [hss, hsl, bind_ok]
    rw [hmem_ok, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show reasm.Reassembly.recount mem { r with memory := mem', slots := backS (idxBackS { sl2 with phase := .Free }) } = _
    rw [hidxBackS]
    exact hrec
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hlaws
        dataMaxBound := hdm
        dataMaxAligned := halign
        holdingBound := hhold_bound
        memSlices := ⟨ss', bs', hss'_ref, hbs'_ref, by rw [hss'_len]; exact hcnt,
          by rw [hbs'_len]; exact hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r', rMid] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val freeSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        exact
          { blocks01 := fun b hb => Or.inl (hclean_idx b hb)
            freeClean := fun _ b hb => hclean_idx b hb
            reachBound := by show sl2.reach.val ≤ r.data_max.val; rw [hsl2v, ← hslv]; exact hsl_wf.reachBound
            headBound := fun hne => absurd rfl hne
            zeroBound := fun hne => absurd rfl hne
            totalBound := fun hne => absurd rfl hne
            tailClean := fun hne => absurd rfl hne
            keyCanon := fun hne => absurd rfl hne }
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact slotWf_of_mem_eq halign (hother_mem i heq) ((hswfs i hi).toWf heq)
    · intro i hi
      dsimp only [r', rMid] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val freeSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(fun h => nomatch h), fun h => absurd h.symm hhold_ne⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hheld i hi heq
    · intro i j hi hj hne hacti hactj
      dsimp only [r', rMid] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val freeSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx; rw [List.getElem_set_self] at hacti; cases hacti
      · by_cases hjidx : j = idx.val
        · subst hjidx; rw [List.getElem_set_self] at hactj; cases hactj
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  refine ⟨r', hfree_ok, hwf', rfl, rfl, rfl, ?_⟩
  intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
  rw [hss, Result.ok.injEq] at h1; subst h1
  rw [hbs, Result.ok.injEq] at hb1; subst hb1
  rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
  rw [hbs'_ref, Result.ok.injEq] at hb1'; subst hb1'
  refine ⟨hev, hss'_len, hbs'_len, ?_, hother_mem⟩
  intro h; rw [hss'_val]; simp only [freeSl, hsl2v]

theorem reasm_free_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key)) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        r'.earliest.val = minWake (ss'.val.take r'.count.val) ∧
        ss'.length = ss.length ∧
        bs'.length = bs.length ∧
        (∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Free }) ∧
        (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
          p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hslices
  exact reasm_free_wf_exc_spec mem r idx hlaws hdm halign hhold_bound hidx hhold_ne
    ⟨ss, bs, hss, hbs, hcnt, hblen, fun i hi => (hswfs i hi).toExc idx.val, hheld, huniq⟩

/-- Freeing slot `idx ≠ r.holding` when every active slot `i ≠ idx`
already matches `qrRest` (e.g., right after `unit_mut` in `v4::reassembled`/`v6::reassembled`,
or inside `release`). -/
theorem reasm_free_other_exc_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmInv mem cfg r' qrRest ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq, hact_qr, hqr_act⟩ := hslices
  have hwf_slices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWfExc idx.val r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) :=
    ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩
  obtain ⟨r', hfree, hwf', hcnt', hdm', hhold', hrel⟩ :=
    reasm_free_wf_exc_spec mem r idx hlaws hdm halign hhold_bound hidx hhold_ne hwf_slices
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  obtain ⟨hearl', hss'_len, hbs'_len, hss'_set, hother_mem⟩ := hrel ss bs ss' bs' hss hbs hss' hbs'
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hss'_val := hss'_set hidx_vl
  refine ⟨r', hfree, ?_, hcnt', hdm', hhold'⟩
  refine
    { wf := hwf'
      pairwise := hpw
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
  rw [hss', Result.ok.injEq] at hss1; subst hss1
  rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
  refine ⟨hearl', ?_, ?_⟩
  · intro i hi hilen hact
    have hget : ss'.val[i]'hilen = (ss.val.set idx.val { ss.val[idx.val]'hidx_vl with phase := .Free })[i]'(by
        rw [← hss'_val]; exact hilen) := by simp only [hss'_val]
    rw [hget] at hact ⊢
    by_cases heq : i = idx.val
    · subst heq; rw [List.getElem_set_self] at hact; cases hact
    · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
      have hi0 : i < r.count.val := by rw [← hcnt']; exact hi
      have hilen0 : i < ss.val.length := by simp only [Slice.length] at hss'_len; omega
      obtain ⟨q, hmem, hm⟩ := hact_qr i hi0 hilen0 heq hact
      have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
        simp only [Slice.length] at hblen
        exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen
      refine ⟨q, hmem, ?_⟩
      rw [hdm']
      exact slotMatches_of_mem_eq halign hblen_i hbs'_len (hother_mem i heq) hm
  · intro k q hmem
    obtain ⟨i, hicnt, hilen0, hine, hact, hm⟩ := hqr_act k q hmem
    have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
    have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
      simp only [Slice.length] at hblen
      exact Nat.le_trans (Nat.mul_le_mul_right _ hicnt) hblen
    refine ⟨i, by rw [hcnt']; exact hicnt, hilen', ?_, ?_⟩
    · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
    · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']
      exact slotMatches_of_mem_eq halign hblen_i hbs'_len (hother_mem i hine) hm

theorem reasm_free_other_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hlaws : ReasmSliceLaws mem)
    (hdm : r.data_max.val ≤ 65472) (halign : r.data_max.val % 8 = 0)
    (hhold_bound : r.holding.val ≤ r.count.val)
    (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hslices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
      ∃ (hcnt : r.count.val ≤ ss.length),
        r.count.val * slotBytesNat r.data_max.val ≤ bs.length ∧
        (∀ (i : Nat) (hi : i < r.count.val),
          SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at hcnt; omega))) ∧
        (∀ (i : Nat) (hi : i < r.count.val), i ≠ idx.val →
          ((ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase = .Held ↔ i = r.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
          i ≠ j →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).phase.isActive = true →
          (ss.val[i]'(by simp only [Slice.length] at hcnt; omega)).key ≠
            (ss.val[j]'(by simp only [Slice.length] at hcnt; omega)).key) ∧
        (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
          (ss.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
            (ss.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmInv mem cfg r' qrRest ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq, hact_qr, hqr_act⟩ := hslices
  exact reasm_free_other_exc_spec mem cfg r qrRest idx hlaws hdm halign hhold_bound hidx hhold_ne hpw
    ⟨ss, bs, hss, hbs, hcnt, hblen, fun i hi => (hswfs i hi).toExc idx.val, hheld, huniq, hact_qr, hqr_act⟩

/-- `reasm.Reassembly.free` under `ReasmInv`: frees slot `idx ≠ r.holding`, removing its key
from `qr` (if active) or leaving `qr` unchanged (if already `Free`). -/
theorem reasm_free_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hhold_ne : r.holding.val ≠ idx.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let sl := ss.val[idx.val]'h
        let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
        reasm.Reassembly.free mem r idx = ok r' ∧
        ReasmInv mem cfg r' qr' ∧
        r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let sl := ss.val[idx.val]'hidx_vl
  let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) := by
    dsimp only [qr']; split_ifs
    · exact pairwise_filter hinv.pairwise _
    · exact hinv.pairwise
  have hfree := reasm_free_other_spec mem cfg r qr' idx hinv.wf.laws hinv.wf.dataMaxBound
    hinv.wf.dataMaxAligned hinv.wf.holdingBound hidx hhold_ne hpw'
    ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs,
      fun i hi _ => hheld i hi,
      huniq,
      fun i hi hilen hne hact => by
        obtain ⟨q, hmem, hm⟩ := hact_qr i hi hilen hact
        refine ⟨q, ?_, hm⟩
        dsimp only [qr']
        split_ifs with hsl_act
        · rw [List.mem_filter]
          refine ⟨hmem, decide_eq_true ?_⟩
          intro hkeq
          have hcanon_sl : KeyCanonical sl.key := (hswfs idx.val hidx).keyCanon (by
            intro hf; rw [hf] at hsl_act; cases hsl_act)
          exact huniq i idx.val hi hidx hne hact hsl_act (keyOf_inj hm.keyCanon hcanon_sl hkeq)
        · exact hmem,
      fun k q hmem => by
        dsimp only [qr'] at hmem
        split_ifs at hmem with hsl_act
        · rw [List.mem_filter] at hmem
          obtain ⟨hmem_qr, hkne⟩ := hmem
          simp only [decide_eq_true_eq] at hkne
          obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem_qr
          have hine : i ≠ idx.val := by
            intro heq; subst heq
            exact hkne hm.keyEq
          exact ⟨i, hicnt, hilen, hine, hact, hm⟩
        · obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem
          have hine : i ≠ idx.val := by
            intro heq; subst heq
            exact hsl_act hact
          exact ⟨i, hicnt, hilen, hine, hact, hm⟩⟩
  obtain ⟨r', hok, hinv', hcnt', hdm'⟩ := hfree
  exact ⟨hidx_vl, r', hok, hinv', hcnt', hdm'⟩

/-! ### `abandon` -/

theorem reasm_abandon_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', reasm.Reassembly.abandon mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Abandoned } := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  have hidx_act : (ss.val[idx.val]'hidx_vl).phase.isActive = true := hact ss hss hidx_vl
  have hidx_ne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by
    intro hf; rw [hf] at hidx_act; cases hidx_act
  have hidx_ne_held : (ss.val[idx.val]'hidx_vl).phase ≠ .Held := by
    intro hh; rw [hh] at hidx_act; cases hidx_act
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let abSl : reasm.Slot := { sl with phase := .Abandoned }
  let ss' := ss.set idx abSl
  have hss'_val : ss'.val = ss.val.set idx.val abSl := Slice.set_val_eq ss idx abSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS ss' }
  have hab_ok : reasm.Reassembly.abandon mem r idx = ok r' := by
    unfold reasm.Reassembly.abandon
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show ok { r with slots := backS (idxBackS { sl with phase := .Abandoned }) } = ok r'
    rw [hidxBackS]
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := hwas.blocks01
            freeClean := fun h => nomatch h
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hidx_ne_free
            zeroBound := fun _ => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound hidx_ne_free
            totalBound := fun _ => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound hidx_ne_free
            tailClean := fun _ => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean hidx_ne_free
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hidx_ne_free }
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hswfs i hi
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        exact ⟨(fun h => nomatch h), fun h => absurd ((hheld idx.val hidx).mpr h) hidx_ne_held⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val abSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx
        have hjne : j ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at ⊢
        rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne hidx_act hactj
      · by_cases hjidx : j = idx.val
        · subst hjidx
          rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_self] at ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti hidx_act
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  refine ⟨r', hab_ok, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ss1 ss1' h1 h1'
  rw [hss, Result.ok.injEq] at h1; subst h1
  rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
  refine ⟨hss'_len, fun h => ?_⟩
  rw [hss'_val]; simp only [abSl, hslv]

/-- `reasm.Reassembly.abandon` under `ReasmInv`: marks active slot `idx` as
`Abandoned` and updates its `qr` entry to `{ q with abandoned := true }`. -/
theorem reasm_abandon_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly)
        (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let k := keyOf (ss.val[idx.val]'h).key
        (k, q) ∈ qr ∧
        reasm.Reassembly.abandon mem r idx = ok r' ∧
        ReasmInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k)) ++ [(k, { q with abandoned := true })]) ∧
        r'.count = r.count ∧ r'.data_max = r.data_max := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hcnt, _, hswfs, _, huniq⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hidx_act : (ss.val[idx.val]'hidx_vl).phase.isActive = true := hact ss hss hidx_vl
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨q, hmem_q, hm_q⟩ := hact_qr idx.val hidx hidx_vl hidx_act
  obtain ⟨r', hab, hwf', hcnt', hdm', hhold', hearl', hmem', hss_rel⟩ :=
    reasm_abandon_wf_spec mem r idx hinv.wf hidx hact
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨hss'_len, hss'_set⟩ := hss_rel ss ss' hss hss'
  have hss'_val := hss'_set hidx_vl
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  let abSl : reasm.Slot := { ss.val[idx.val]'hidx_vl with phase := .Abandoned }
  let qr' := qr.filter (fun e => decide (e.1 ≠ k)) ++ [(k, { q with abandoned := true })]
  have hearl_eq' : r'.earliest.val = minWake (ss'.val.take r'.count.val) := by
    rw [hearl', hcnt', hearl, hss'_val, list_take_set]
    have hlt_take : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have hsame : slotWakeOpt abSl = slotWakeOpt ((ss.val.take r.count.val)[idx.val]'hlt_take) := by
      rw [List.getElem_take]
      unfold slotWakeOpt
      dsimp only [abSl]
      rw [hidx_act]; rfl
    symm
    exact minWake_set_same_wake _ idx.val abSl hlt_take hsame
  have hab_match : SlotMatches cfg r.data_max.val bs idx.val abSl k { q with abandoned := true } :=
    { keyEq := hm_q.keyEq
      keyCanon := hm_q.keyCanon
      phaseMatch := Or.inr ⟨rfl, rfl⟩
      deadlineEq := hm_q.deadlineEq
      firstEq := hm_q.firstEq
      timeoutEq := hm_q.timeoutEq
      lastWitness := fun h => by cases h
      gathering := fun h => by cases h }
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) :=
    pairwise_append_fresh (pairwise_filter hinv.pairwise k) k { q with abandoned := true }
      (fun v' hm => by rw [List.mem_filter] at hm; simp at hm)
  refine ⟨hidx_vl, q, r', hmem_q, hab, ?_, hcnt', hdm'⟩
  refine
    { wf := hwf'
      pairwise := hpw'
      matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
  rw [hss', Result.ok.injEq] at hss1; subst hss1
  rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
  refine ⟨hearl_eq', ?_, ?_⟩
  · intro i hi hilen hacti
    have hget : ss'.val[i]'hilen = (ss.val.set idx.val abSl)[i]'(by rw [← hss'_val]; exact hilen) := by
      generalize hL : ss'.val = L at hilen hss'_val ⊢; subst hss'_val; rfl
    rw [hget] at hacti ⊢
    by_cases heq : i = idx.val
    · subst heq
      rw [List.getElem_set_self]
      refine ⟨{ q with abandoned := true }, List.mem_append_right _ List.mem_cons_self, ?_⟩
      rw [hdm']; exact hab_match
    · rw [List.getElem_set_ne (Ne.symm heq)] at hacti ⊢
      have hi0 : i < r.count.val := by rw [← hcnt']; exact hi
      have hilen0 : i < ss.val.length := by show i < ss.length; have : i < ss'.length := hilen; omega
      obtain ⟨qi, hmemi, hmi⟩ := hact_qr i hi0 hilen0 hacti
      have hkne : keyOf (ss.val[i]'hilen0).key ≠ k := by
        intro hkeq
        exact huniq i idx.val hi0 hidx heq hacti hidx_act (keyOf_inj hmi.keyCanon hm_q.keyCanon hkeq)
      refine ⟨qi, List.mem_append_left _ (List.mem_filter.mpr ⟨hmemi, decide_eq_true hkne⟩), ?_⟩
      rw [hdm']; exact hmi
  · intro k' q' hmem'
    rcases List.mem_append.mp hmem' with hfilt | hnew
    · rw [List.mem_filter] at hfilt
      obtain ⟨hmem_qr, hkne⟩ := hfilt
      simp only [decide_eq_true_eq] at hkne
      obtain ⟨i, hicnt, hilen0, hacti, hmi⟩ := hqr_act k' q' hmem_qr
      have hine : i ≠ idx.val := by
        intro heq; subst heq; exact hkne hmi.keyEq
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, by rw [hcnt']; exact hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hacti
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine), hdm']; exact hmi
    · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
      obtain ⟨rfl, rfl⟩ := hnew
      have hilen' : idx.val < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨idx.val, by rw [hcnt']; exact hidx, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_self]; rfl
      · simp only [hss'_val, List.getElem_set_self, hdm']; exact hab_match

/-! ### `ends` -/

theorem reasm_ends_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx endPos : Usize) (more : Bool)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hend : endPos.val ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.ends mem r idx endPos more = ok (okFlag, r') ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          let sl := ss.val[idx.val]'h
          (more = true →
            (okFlag = true ↔ sl.total = reasm.UNKNOWN ∨ endPos.val ≤ sl.total.val) ∧
            ss'.val = ss.val) ∧
          (more = false →
            (okFlag = true ↔ (sl.total = reasm.UNKNOWN ∨ sl.total = endPos) ∧ sl.reach.val ≤ endPos.val) ∧
            (okFlag = false → ss'.val = ss.val) ∧
            (okFlag = true → ss'.val = ss.val.set idx.val { sl with total := endPos } ∧
              endPos ≠ reasm.UNKNOWN)) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  have hph_g : (ss.val[idx.val]'hidx_vl).phase = .Gathering := hgath ss hss hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g]; intro h; cases h
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  have hum := usize_max_ge
  have hend_ne_unk : endPos ≠ reasm.UNKNOWN := by
    intro h
    have : endPos.val = Usize.max := by rw [h, unknown_val]
    have := hwf.dataMaxBound
    omega
  have hsame_set : (ss.set idx sl).val = ss.val := by
    rw [Slice.set_val_eq, hslv, List.set_getElem_self]
  have hsame_len : (ss.set idx sl).length = ss.length := by
    simp only [Slice.length, hsame_set]
  have hsame_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS (ss.set idx sl)) =
      ok (ss.set idx sl) := hrefS _ hsame_len
  have hwf_same : ReasmWf mem { r with slots := backS (ss.set idx sl) } := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss.set idx sl, bs, hsame_ref, hbs, by rw [hsame_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi; simp only [hsame_set]; exact hswfs i hi
    · intro i hi; simp only [hsame_set]; exact hheld i hi
    · intro i j hi hj hne; simp only [hsame_set]; exact huniq i j hi hj hne
  cases more with
  | true =>
    let flg : Bool := (sl.total = reasm.UNKNOWN) || (endPos <= sl.total)
    let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS (ss.set idx sl) }
    refine ⟨flg, r', ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · unfold reasm.Reassembly.ends
      rw [hmutS, bind_ok]
      show (Std.bind (Slice.index_mut_usize ss idx) _) = _
      rw [hidxMutS, bind_ok]
      show ok (flg, { r with slots := backS (idxBackS sl) }) = ok (flg, r')
      rw [hidxBackS]
    · intro ss1 ss1' h1 h1'
      rw [hss, Result.ok.injEq] at h1; subst h1
      rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
      refine ⟨hsame_len, fun h => ⟨fun _ => ⟨?_, hsame_set⟩, fun hf => nomatch hf⟩⟩
      simp only [flg, Bool.or_eq_true, decide_eq_true_eq, hslv]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by scalar_tac)
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (by scalar_tac)
  | false =>
    by_cases hbad1 : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true
    · let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS (ss.set idx sl) }
      refine ⟨false, r', ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · unfold reasm.Reassembly.ends
        rw [hmutS, bind_ok]
        show (Std.bind (Slice.index_mut_usize ss idx) _) = _
        rw [hidxMutS, bind_ok]
        show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
          ok (false, { r with slots := backS (idxBackS sl) }) else _) = ok (false, r')
        simp only [hbad1, ↓reduceIte, hidxBackS, r']
      · intro ss1 ss1' h1 h1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
        obtain ⟨hne1, hne2⟩ := Bool.and_eq_true _ _ |>.mp hbad1
        have h1' : sl.total ≠ reasm.UNKNOWN := bne_iff_ne.mp hne1
        have h2' : sl.total ≠ endPos := bne_iff_ne.mp hne2
        refine ⟨hsame_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, fun _ => hsame_set, fun ht => nomatch ht⟩⟩⟩
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hor; rw [← hslv] at hor
        rcases hor with h1 | h2
        · exact absurd h1 h1'
        · exact absurd h2 h2'
    · have hbad1_f : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = false :=
        Bool.eq_false_iff.mpr hbad1
      have htot_ok : sl.total = reasm.UNKNOWN ∨ sl.total = endPos := by
        by_cases hu : sl.total = reasm.UNKNOWN
        · exact Or.inl hu
        · right
          by_contra hne
          apply hbad1
          rw [Bool.and_eq_true]
          exact ⟨bne_iff_ne.mpr hu, bne_iff_ne.mpr hne⟩
      by_cases hbad2 : sl.reach > endPos
      · have hgt : endPos.val < sl.reach.val := by scalar_tac
        let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS (ss.set idx sl) }
        refine ⟨false, r', ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
        · unfold reasm.Reassembly.ends
          rw [hmutS, bind_ok]
          show (Std.bind (Slice.index_mut_usize ss idx) _) = _
          rw [hidxMutS, bind_ok]
          show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
            ok (false, { r with slots := backS (idxBackS sl) })
            else if sl.reach > endPos then ok (false, { r with slots := backS (idxBackS sl) })
            else _) = ok (false, r')
          simp only [hbad1_f, Bool.false_eq_true, ↓reduceIte, hbad2, hidxBackS, r']
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
          refine ⟨hsame_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, fun _ => hsame_set, fun ht => nomatch ht⟩⟩⟩
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ hle; rw [← hslv] at hle; omega
      · have hreach_le : sl.reach.val ≤ endPos.val := by scalar_tac
        let newSl : reasm.Slot := { sl with total := endPos }
        let ss' := ss.set idx newSl
        have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
        have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
        have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
          hrefS ss' hss'_len
        let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS ss' }
        have hwf' : ReasmWf mem r' := by
          refine
            { laws := hwf.laws
              dataMaxBound := hwf.dataMaxBound
              dataMaxAligned := hwf.dataMaxAligned
              holdingBound := hwf.holdingBound
              memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
          · intro i hi
            dsimp only [r'] at hi
            have hil' : i < ss'.val.length := by show i < ss'.length; omega
            rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
              simp only [hss'_val]]
            by_cases heq : i = idx.val
            · subst heq
              rw [List.getElem_set_self]
              have hwas := hswfs idx.val hidx
              exact
                { blocks01 := hwas.blocks01
                  freeClean := fun hf => by change sl.phase = .Free at hf; rw [hslv, hph_g] at hf; cases hf
                  reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
                  headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hne_free
                  zeroBound := fun _ => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound hne_free
                  totalBound := fun _ => Or.inr ⟨hreach_le, hend⟩
                  tailClean := fun _ => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean hne_free
                  keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free }
            · rw [List.getElem_set_ne (Ne.symm heq)]
              exact hswfs i hi
          · intro i hi
            dsimp only [r'] at hi
            have hil' : i < ss'.val.length := by show i < ss'.length; omega
            rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
              simp only [hss'_val]]
            by_cases heq : i = idx.val
            · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
          · intro i j hi hj hne hacti hactj
            dsimp only [r'] at hi hj
            have hili : i < ss'.val.length := by show i < ss'.length; omega
            have hilj : j < ss'.val.length := by show j < ss'.length; omega
            have hget : ∀ k (hk : k < ss'.val.length),
                ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
              intro k hk; simp only [hss'_val]
            rw [hget i hili] at hacti ⊢
            rw [hget j hilj] at hactj ⊢
            by_cases hiidx : i = idx.val
            · subst hiidx
              have hjne : j ≠ idx.val := Ne.symm hne
              rw [List.getElem_set_self] at hacti ⊢
              rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
              show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne (by rw [← hslv]; exact hacti) hactj
            · by_cases hjidx : j = idx.val
              · subst hjidx
                rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
                rw [List.getElem_set_self] at hactj ⊢
                show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti (by rw [← hslv]; exact hactj)
              · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
                rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
                exact huniq i j hi hj hne hacti hactj
        refine ⟨true, r', ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
        · unfold reasm.Reassembly.ends
          rw [hmutS, bind_ok]
          show (Std.bind (Slice.index_mut_usize ss idx) _) = _
          rw [hidxMutS, bind_ok]
          show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
            ok (false, { r with slots := backS (idxBackS sl) })
            else if sl.reach > endPos then ok (false, { r with slots := backS (idxBackS sl) })
            else ok (true, { r with slots := backS (idxBackS { sl with total := endPos }) })) = ok (true, r')
          simp only [hbad1_f, Bool.false_eq_true, ↓reduceIte, hbad2, hidxBackS, ss', r', newSl]
        · intro ss1 ss1' h1 h1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
          refine ⟨hss'_len, fun h => ⟨(fun ht => nomatch ht), fun _ => ⟨?_, (fun hf => nomatch hf), fun _ => ?_⟩⟩⟩
          · simp only [true_iff, ← hslv]; exact ⟨htot_ok, hreach_le⟩
          · exact ⟨by rw [hss'_val]; simp only [newSl, hslv], hend_ne_unk⟩

/-- `ends` refuses an end below the slot's known end whatever `more` says, and changes nothing. This holds
in the state between `place` and `ends` (`ReasmWfExc`), where the slot's `reach` already lies past its `total`. -/
theorem reasm_ends_bad_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx endPos : Usize) (more : Bool)
    (hwf : ReasmWfExc mem r idx.val) (hidx : idx.val < r.count.val)
    (hbad : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).total ≠ reasm.UNKNOWN ∧ (ss.val[idx.val]'h).total.val < endPos.val) :
    ∃ r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe,
      reasm.Reassembly.ends mem r idx endPos more = ok (false, r') ∧
      ReasmWfExc mem r' idx.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' → ss'.val = ss.val := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  obtain ⟨hne_unk, hlt⟩ := hbad ss hss hidx_vl
  rw [← hslv] at hne_unk hlt
  have hsame_set : (ss.set idx sl).val = ss.val := by
    rw [Slice.set_val_eq, hslv, List.set_getElem_self]
  have hsame_len : (ss.set idx sl).length = ss.length := by
    simp only [Slice.length, hsame_set]
  have hsame_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS (ss.set idx sl)) =
      ok (ss.set idx sl) := hrefS _ hsame_len
  have hwf_same : ReasmWfExc mem { r with slots := backS (ss.set idx sl) } idx.val := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss.set idx sl, bs, hsame_ref, hbs, by rw [hsame_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi; simp only [hsame_set]; exact hswfs i hi
    · intro i hi; simp only [hsame_set]; exact hheld i hi
    · intro i j hi hj hne; simp only [hsame_set]; exact huniq i j hi hj hne
  have hne_end : sl.total ≠ endPos := fun he => by rw [he] at hlt; exact Nat.lt_irrefl _ hlt
  refine ⟨{ r with slots := backS (ss.set idx sl) }, ?_, hwf_same, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.ends
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    cases more with
    | true =>
      have hnle : ¬ (endPos ≤ sl.total) := by intro h; scalar_tac
      show ok (decide (sl.total = reasm.UNKNOWN) || decide (endPos ≤ sl.total),
        { r with slots := backS (idxBackS sl) }) = _
      simp only [hne_unk, hnle, decide_false, Bool.or_self, hidxBackS]
    | false =>
      have hbad1 : ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne_unk, bne_iff_ne.mpr hne_end⟩
      show (if ((sl.total != reasm.UNKNOWN) && (sl.total != endPos)) = true then
        ok (false, { r with slots := backS (idxBackS sl) }) else _) = _
      simp only [hbad1, ↓reduceIte, hidxBackS]
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hsame_ref, Result.ok.injEq] at h1'; subst h1'
    exact hsame_set

/-! ### `mark_ecn` -/

theorem mark_ecn_bit_iff (n : Nat) :
    (n &&& 9) ≠ 9 ↔ ¬ (n.testBit 0 = true ∧ n.testBit 3 = true) := by
  constructor
  · intro hne ⟨h0, h3⟩
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    match k with
    | 0 => simp [h0]
    | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
    | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
    | 3 => simp [h3]
    | k + 4 =>
      have h9 : (9 : Nat).testBit (k + 4) = false :=
        Nat.testBit_lt_two_pow (by
          have hpow : 16 ≤ 2 ^ (k + 4) :=
            Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
          omega)
      simp [h9]
  · intro hnot heq
    apply hnot
    have h0 : (n &&& 9).testBit 0 = (9 : Nat).testBit 0 := congrArg (fun x => x.testBit 0) heq
    have h3 : (n &&& 9).testBit 3 = (9 : Nat).testBit 3 := congrArg (fun x => x.testBit 3) heq
    rw [Nat.testBit_and, show (9 : Nat).testBit 0 = true by decide, Bool.and_true] at h0
    rw [Nat.testBit_and, show (9 : Nat).testBit 3 = true by decide, Bool.and_true] at h3
    exact ⟨h0, h3⟩

theorem reasm_mark_ecn_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize) (code : U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) :
    ∃ (okFlag : Bool) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.mark_ecn mem r idx code = ok (okFlag, r') ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.earliest = r.earliest ∧ r'.memory = r.memory ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ss'.length = ss.length ∧
        ∀ (h : idx.val < ss.val.length),
          ∃ ecn' : U8,
            ecn'.val = (ss.val[idx.val]'h).ecn.val ||| 2 ^ (code.val % 4) ∧
            ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with ecn := ecn' } ∧
            (okFlag = true ↔ (ecn'.val &&& 9) ≠ 9) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let i : U8 := code &&& 3#u8
  have hiv : i.val = code.val % 4 := by
    simp only [i, UScalar.val_and]
    have : (3#u8).val = 2 ^ 2 - 1 := by scalar_tac
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hilt : i.val < 8 := by rw [hiv]; omega
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 i hilt)
  have hi1_eq : i1.val = 2 ^ (code.val % 4) := by
    have hpow : (1#u8).val <<< i.val = 2 ^ (code.val % 4) := by
      rw [hiv, show (1#u8).val = 1 by scalar_tac, Nat.shiftLeft_eq, Nat.one_mul]
    have hlt256 : 2 ^ (code.val % 4) < U8.size := by
      have hm : code.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have hle : 2 ^ (code.val % 4) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsz : U8.size = 256 := by simp [U8.size, U8.numBits]
      omega
    rw [hi1v, hpow, Nat.mod_eq_of_lt hlt256]
  let i2 : U8 := sl.ecn ||| i1
  have hi2v : i2.val = sl.ecn.val ||| 2 ^ (code.val % 4) := by
    simp only [i2, UScalar.val_or, hi1_eq]
  let i3 : U8 := i2 &&& 9#u8
  have hi3v : i3.val = i2.val &&& 9 := by
    simp only [i3, UScalar.val_and, show (9#u8).val = 9 by scalar_tac]
  let newSl : reasm.Slot := { sl with ecn := i2 }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS ss' }
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro j hj
      dsimp only [r'] at hj
      have hjl' : j < ss'.val.length := by show j < ss'.length; omega
      rw [show ss'.val[j]'hjl' = (ss.val.set idx.val newSl)[j]'(by rw [← hss'_val]; exact hjl') by
        simp only [hss'_val]]
      by_cases heq : j = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := hwas.blocks01
            freeClean := fun hf => hwas.freeClean (by show (ss.val[idx.val]'(by show idx.val < ss.length; omega)).phase = .Free; rw [← hslv]; exact hf)
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun hne => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound (by rw [← hslv]; exact hne)
            zeroBound := fun hne => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound (by rw [← hslv]; exact hne)
            totalBound := fun hne => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound (by rw [← hslv]; exact hne)
            tailClean := fun hne => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean (by rw [← hslv]; exact hne)
            keyCanon := fun hne => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon (by rw [← hslv]; exact hne) }
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hswfs j hj
    · intro j hj
      dsimp only [r'] at hj
      have hjl' : j < ss'.val.length := by show j < ss'.length; omega
      rw [show ss'.val[j]'hjl' = (ss.val.set idx.val newSl)[j]'(by rw [← hss'_val]; exact hjl') by
        simp only [hss'_val]]
      by_cases heq : j = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld j hj
    · intro j1 j2 hj1 hj2 hne hact1 hact2
      dsimp only [r'] at hj1 hj2
      have hjl1 : j1 < ss'.val.length := by show j1 < ss'.length; omega
      have hjl2 : j2 < ss'.val.length := by show j2 < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget j1 hjl1] at hact1 ⊢
      rw [hget j2 hjl2] at hact2 ⊢
      by_cases h1 : j1 = idx.val
      · subst h1
        have h2ne : j2 ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at hact1 ⊢
        rw [List.getElem_set_ne (Ne.symm h2ne)] at hact2 ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j2 hidx hj2 hne (by rw [← hslv]; exact hact1) hact2
      · by_cases h2 : j2 = idx.val
        · subst h2
          rw [List.getElem_set_ne (Ne.symm h1)] at hact1 ⊢
          rw [List.getElem_set_self] at hact2 ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq j1 idx.val hj1 hidx hne hact1 (by rw [← hslv]; exact hact2)
        · rw [List.getElem_set_ne (Ne.symm h1)] at hact1 ⊢
          rw [List.getElem_set_ne (Ne.symm h2)] at hact2 ⊢
          exact huniq j1 j2 hj1 hj2 hne hact1 hact2
  refine ⟨i3 != 9#u8, r', ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.mark_ecn
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (Std.bind (lift (code &&& 3#u8)) _) = _
    simp only [lift, bind_ok, i, hi1, i2, i3, hidxBackS, ss', r', newSl]
  · intro ss1 ss1' h1 h1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
    refine ⟨hss'_len, fun h => ⟨i2, by rw [hi2v, hslv], by rw [hss'_val]; simp only [newSl, hslv], ?_⟩⟩
    rw [bne_iff_ne]
    constructor
    · intro hne heqv
      exact hne (UScalar.eq_of_val_eq (by rw [hi3v, heqv]; scalar_tac))
    · intro hne heq
      exact hne (by rw [← hi3v, heq]; scalar_tac)

/-! ### `place` -/

private theorem place_write_step {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (idx start en blocks first last : Usize) (data : Slice U8)
    (hwf : ReasmWf mem r)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hidx : idx.val < r.count.val)
    (hph_g : ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (hend_val : en.val = start.val + data.length)
    (hdata_pos : 0 < data.length)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hblocksv : blocks.val = slotBlocksOff r.data_max.val idx.val)
    (hfirstv : first.val = start.val / 8)
    (hlastv : last.val = ceilDiv8 (start.val + data.length)) :
    ∃ r' ss' bs',
      (do
        let i5 ← reasm.Reassembly.base mem r idx
        let i6 ← i5 + reasm.HEAD
        let data_at ← i6 + start
        let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
        let i7 := Slice.len data
        let i8 ← data_at + i7
        let (s3, index_mut_back) ←
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
            { start := data_at, «end» := i8 }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data
        let s5 := index_mut_back s4
        let t := as_mut_back s5
        let (s6, as_mut_back1) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut t
        let i3 ← blocks + first
        let i4 ← blocks + last
        let (s7, index_mut_back1) ←
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s6
            { start := i3, «end» := i4 }
        let s8 ← core.slice.Slice.fill core.clone.CloneU8 s7 1#u8
        let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
        let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
        if en > slot.reach then
          ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 { slot with reach := en }) })
        else
          ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 slot) })) = ok (reasm.Placed.In, r') ∧
      ReasmWfExc mem r' idx.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' ∧
      ss'.length = ss.length ∧ bs'.length = bs.length ∧
      (∀ (h : idx.val < ss.val.length),
        let sl := ss.val[idx.val]'h
        let newReach : Usize := if en > sl.reach then en else sl.reach
        newReach.val = max sl.reach.val (start.val + data.length) ∧
        ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
      (∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
        bs'.val[p]? = bs.val[p]?) ∧
      (∀ pos < r.data_max.val,
        bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
          if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
          else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?) ∧
      (∀ b < r.data_max.val / 8,
        bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
          if first.val ≤ b ∧ b < last.val then some 1#u8
          else bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
      (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
        p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  have hfl_le : first.val ≤ last.val ∧ last.val ≤ r.data_max.val / 8 := by
    rw [hfirstv, hlastv]; unfold ceilDiv8; omega
  obtain ⟨i5, hi5, hi5v⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨i6, hi6, hi6v⟩ := usize_add_ok i5 reasm.HEAD (by rw [hi5v, head_val]; omega)
  obtain ⟨data_at, hda, hdav⟩ := usize_add_ok i6 start (by rw [hi6v, hi5v, head_val]; omega)
  obtain ⟨backB1, hmutB1, hrefB1⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨i8, hi8, hi8v⟩ := usize_add_ok data_at (Slice.len data)
    (by rw [hdav, hi6v, hi5v, head_val]; show _ + data.length ≤ _; omega)
  obtain ⟨s3, idxBack1, hidx1, _, hs3l, hidxBack1⟩ := slice_range_index_mut_ok bs data_at i8
    (by rw [hi8v]; omega) (by rw [hi8v, hdav, hi6v, hi5v, head_val]; show _ + data.length ≤ _; omega)
  have hcopy_len : s3.length = data.length := by
    rw [hs3l, hi8v]; show data_at.val + data.length - data_at.val = data.length; omega
  have hcopy := slice_copy_u8_ok s3 data hcopy_len
  let bs1 := idxBack1 data
  have hbs1_eq : bs1 = bs.setSlice! data_at.val data.val := hidxBack1 data
  have hbs1_len : bs1.length = bs.length := by
    simp only [Slice.length, hbs1_eq, Slice.setSlice!_val, List.length_setSlice!]
  have hbs1_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB1 bs1) = ok bs1 :=
    hrefB1 bs1 hbs1_len
  obtain ⟨backB2, hmutB2, hrefB2⟩ := sliceLawful_as_mut hwf.laws.2 (backB1 bs1) bs1 hbs1_ref
  obtain ⟨bStart, hbStart, hbStartv⟩ := usize_add_ok blocks first
    (by rw [hblocksv]; unfold slotBlocksOff; omega)
  obtain ⟨bEnd, hbEnd, hbEndv⟩ := usize_add_ok blocks last
    (by rw [hblocksv]; unfold slotBlocksOff; omega)
  obtain ⟨s7, idxBack2, hidx2, _, hs7l, hidxBack2⟩ := slice_range_index_mut_ok bs1 bStart bEnd
    (by rw [hbStartv, hbEndv]; omega)
    (by rw [hbs1_len, hbEndv, hblocksv]; unfold slotBlocksOff; omega)
  obtain ⟨s8, hfill, hs8l, hs8v⟩ := slice_fill_u8_ok s7 1#u8
  let bs' := idxBack2 s8
  have hbs'_eq : bs' = bs1.setSlice! bStart.val s8.val := hidxBack2 s8
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
    exact hbs1_len
  have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB2 bs') = ok bs' :=
    hrefB2 bs' (by rw [hbs'_len, hbs1_len])
  have hs8_vlen : s8.val.length = last.val - first.val := by
    show s8.length = last.val - first.val
    rw [hs8l, hs7l, hbEndv, hbStartv]; omega
  have hda_eq : data_at.val = slotBase r.data_max.val idx.val + 128 + start.val := by
    rw [hdav, hi6v, hi5v, head_val]
  have hbs_hdr : ∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
      bs'.val[p]? = bs.val[p]? := by
    intro p hp1 hp2
    rw [hbs'_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by
        rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega),
      hbs1_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by rw [hda_eq]; omega)]
  have hbs_data : ∀ pos < r.data_max.val,
      bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
        if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
        else bs.val[slotBase r.data_max.val idx.val + 128 + pos]? := by
    intro pos hpos
    rw [hbs'_eq, Slice.setSlice!_val, List.setSlice!_getElem?_prefix _ _ _ _ (by
        rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega),
      hbs1_eq, Slice.setSlice!_val]
    by_cases hin : start.val ≤ pos ∧ pos < start.val + data.length
    · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
      have hmid : data_at.val ≤ slotBase r.data_max.val idx.val + 128 + pos ∧
          slotBase r.data_max.val idx.val + 128 + pos - data_at.val < data.val.length ∧
          slotBase r.data_max.val idx.val + 128 + pos < bs.val.length := by
        show data_at.val ≤ _ ∧ _ < data.length ∧ _ < bs.length
        rw [hda_eq]; omega
      rw [List.setSlice!_getElem?_middle bs.val data.val data_at.val _ hmid]
      congr 1; rw [hda_eq]; omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hin)]
      apply List.setSlice!_getElem?_same
      show _ < data_at.val ∨ data_at.val + data.length ≤ _
      rw [hda_eq]; omega
  have hbs_blk : ∀ b < r.data_max.val / 8,
      bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
        if first.val ≤ b ∧ b < last.val then some 1#u8
        else bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
    intro b hb
    rw [hbs'_eq, Slice.setSlice!_val]
    by_cases hin : first.val ≤ b ∧ b < last.val
    · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
      have hmid : bStart.val ≤ slotBlocksOff r.data_max.val idx.val + b ∧
          slotBlocksOff r.data_max.val idx.val + b - bStart.val < s8.val.length ∧
          slotBlocksOff r.data_max.val idx.val + b < bs1.val.length := by
        show bStart.val ≤ _ ∧ _ < s8.val.length ∧ _ < bs1.length
        rw [hbStartv, hblocksv, hs8_vlen, hbs1_len]; unfold slotBlocksOff; omega
      rw [List.setSlice!_getElem?_middle bs1.val s8.val bStart.val _ hmid, hs8v,
          List.getElem?_replicate]
      have : slotBlocksOff r.data_max.val idx.val + b - bStart.val < s7.length := by
        rw [hs7l, hbEndv, hbStartv, hblocksv]; omega
      rw [ite_eq_left_iff.mpr (fun h => absurd this h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hin)]
      rw [List.setSlice!_getElem?_same bs1.val s8.val bStart.val _ (by
          rw [hbStartv, hblocksv, hs8_vlen]; omega),
        hbs1_eq, Slice.setSlice!_val,
        List.setSlice!_getElem?_suffix bs.val data.val data_at.val _ (by
          show data_at.val + data.length ≤ _; rw [hda_eq]; unfold slotBlocksOff; omega)]
  have hbs_other : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
    intro j hjne p hp1 hp2
    rw [hbs'_eq, setSlice_preserves_other_slot hjne
        (by rw [hbStartv, hblocksv]; unfold slotBlocksOff; omega)
        (by rw [hbStartv, hblocksv, hs8_vlen]; unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2,
      hbs1_eq, setSlice_preserves_other_slot hjne
        (by rw [hda_eq]; omega)
        (by show data_at.val + data.length ≤ slotBase r.data_max.val (idx.val + 1); rw [hda_eq]; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2]
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let newReach : Usize := if en > sl.reach then en else sl.reach
  have hnr_val : newReach.val = max sl.reach.val (start.val + data.length) := by
    dsimp only [newReach]
    split_ifs with hgt
    · have : sl.reach.val < en.val := by scalar_tac
      rw [hend_val] at this ⊢; omega
    · have : en.val ≤ sl.reach.val := by scalar_tac
      rw [hend_val] at this; omega
  let newSl : reasm.Slot := { sl with reach := newReach }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hph_g hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { r with memory := backB2 bs', slots := backS ss' }
  have hdo_eq : (do
      let i5 ← reasm.Reassembly.base mem r idx
      let i6 ← i5 + reasm.HEAD
      let data_at ← i6 + start
      let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
      let i7 := Slice.len data
      let i8 ← data_at + i7
      let (s3, index_mut_back) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
          { start := data_at, «end» := i8 }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data
      let s5 := index_mut_back s4
      let t := as_mut_back s5
      let (s6, as_mut_back1) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut t
      let i3 ← blocks + first
      let i4 ← blocks + last
      let (s7, index_mut_back1) ←
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s6
          { start := i3, «end» := i4 }
      let s8 ← core.slice.Slice.fill core.clone.CloneU8 s7 1#u8
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if en > slot.reach then
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 { slot with reach := en }) })
      else
        ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 slot) })) = ok (reasm.Placed.In, r') := by
    rw [hi5, bind_ok, hi6, bind_ok, hda, bind_ok, hmutB1, bind_ok]
    show (Std.bind (data_at + Slice.len data) _) = _
    rw [hi8, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs { start := data_at, «end» := i8 }) _) = _
    rw [hidx1, bind_ok]
    show (Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data) _) = _
    rw [hcopy, bind_ok]
    show (Std.bind (mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut (backB1 bs1)) _) = _
    rw [hmutB2, bind_ok]
    show (Std.bind (blocks + first) _) = _
    rw [hbStart, bind_ok, hbEnd, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs1 { start := bStart, «end» := bEnd }) _) = _
    rw [hidx2, bind_ok]
    show (Std.bind (core.slice.Slice.fill core.clone.CloneU8 s7 1#u8) _) = _
    rw [hfill, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (if en > sl.reach then
      ok (reasm.Placed.In, { r with memory := backB2 (idxBack2 s8), slots := backS (idxBackS { sl with reach := en }) })
    else
      ok (reasm.Placed.In, { r with memory := backB2 (idxBack2 s8), slots := backS (idxBackS sl) })) = ok (reasm.Placed.In, r')
    rw [hidxBackS]
    dsimp only [bs', ss', r', newSl, newReach]
    split_ifs <;> rfl
  have hwf' : ReasmWfExc mem r' idx.val := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss', bs', hss'_ref, hbs'_ref, by rw [hss'_len]; exact hcnt,
          by rw [hbs'_len]; exact hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        refine ⟨
          { blocks01 := fun b hb => by
              rw [hbs_blk b hb]
              split_ifs
              · exact Or.inr rfl
              · exact hwas.blocks01 b hb
            freeClean := fun hf => by change sl.phase = .Free at hf; rw [hph_sl] at hf; cases hf
            reachBound := by
              show newReach.val ≤ r.data_max.val
              have := hwas.reachBound
              rw [hnr_val, hslv]; omega
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hne_free
            zeroBound := fun _ => by
              show sl.zero.val ≤ newReach.val
              have := hwas.zeroBound hne_free
              rw [hnr_val, hslv]; omega
            tailClean := fun _ b hge hb => by
              dsimp only [newSl] at hge
              rw [hbs_blk b hb]
              have hnot_in : ¬ (first.val ≤ b ∧ b < last.val) := by
                rw [hlastv]; intro ⟨_, hlt⟩
                have hle_nr : start.val + data.length ≤ newReach.val := by
                  rw [hnr_val]; exact Nat.le_max_right _ _
                have : ceilDiv8 (start.val + data.length) ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                omega
              simp only [hnot_in, ↓reduceIte]
              have hge_old : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ b := by
                have hle_nr : (ss.val[idx.val]'hidx_vl).reach.val ≤ newReach.val := by
                  rw [hnr_val, hslv]; exact Nat.le_max_left _ _
                have : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                omega
              exact hwas.tailClean hne_free b hge_old hb
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free },
          fun h => absurd rfl h⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact (slotWf_of_mem_eq halign (hbs_other i heq) (hswfs i hi)).toExc _
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx
        have hjne : j ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at hacti ⊢
        rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne (by rw [← hslv]; exact hacti) hactj
      · by_cases hjidx : j = idx.val
        · subst hjidx
          rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_self] at hactj ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti (by rw [← hslv]; exact hactj)
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  exact ⟨r', ss', bs', hdo_eq, hwf', rfl, rfl, rfl, rfl, hss'_ref, hbs'_ref, hss'_len, hbs'_len,
    fun h => ⟨by rw [← hslv]; exact hnr_val, by rw [hss'_val]; simp only [newSl, newReach, hslv]⟩,
    hbs_hdr, hbs_data, hbs_blk, hbs_other⟩

/-- `place` of an empty fragment (`end = start`): the octets and blocks stay as they were, the
slot's `reach` rises to the fragment's end. -/
private theorem place_empty_step {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot) (idx start : Usize) (data : Slice U8)
    (hwf : ReasmWf mem r)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hidx : idx.val < r.count.val)
    (hph_g : ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (hdata0 : data.length = 0)
    (hfit : start.val + data.length ≤ r.data_max.val) :
    ∃ r' ss',
      (do
        let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
        let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
        if start > slot.reach then
          ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 { slot with reach := start }) })
        else
          ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 slot) })) =
        ok (reasm.Placed.In, r') ∧
      ReasmWfExc mem r' idx.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
      r'.memory = r.memory ∧
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' ∧
      ss'.length = ss.length ∧
      (∀ (h : idx.val < ss.val.length),
        let sl := ss.val[idx.val]'h
        ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
          ss'.val = ss.val.set idx.val { sl with reach := newReach }) := by
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let newReach : Usize := if start > sl.reach then start else sl.reach
  have hnr_val : newReach.val = max sl.reach.val start.val := by
    dsimp only [newReach]
    split_ifs with hgt
    · have : sl.reach.val < start.val := by scalar_tac
      omega
    · have : start.val ≤ sl.reach.val := by scalar_tac
      omega
  let newSl : reasm.Slot := { sl with reach := newReach }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hph_g hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hph_g hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with slots := backS ss' }
  have hdo_eq : (do
      let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
      let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
      if start > slot.reach then
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 { slot with reach := start }) })
      else
        ok (reasm.Placed.In, { r with slots := as_mut_back2 (index_mut_back2 slot) })) =
      ok (reasm.Placed.In, r') := by
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show (if start > sl.reach then
      ok (reasm.Placed.In, { r with slots := backS (idxBackS { sl with reach := start }) })
    else
      ok (reasm.Placed.In, { r with slots := backS (idxBackS sl) })) = ok (reasm.Placed.In, r')
    rw [hidxBackS]
    dsimp only [ss', r', newSl, newReach]
    split_ifs <;> rfl
  have hwf' : ReasmWfExc mem r' idx.val := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss', bs0, hss'_ref, hbs0, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        refine ⟨
          { blocks01 := hwas.blocks01
            freeClean := fun hf => by change sl.phase = .Free at hf; rw [hph_sl] at hf; cases hf
            reachBound := by
              show newReach.val ≤ r.data_max.val
              have := hwas.reachBound
              rw [hnr_val, hslv]; omega
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hne_free
            zeroBound := fun _ => by
              show sl.zero.val ≤ newReach.val
              have := hwas.zeroBound hne_free
              rw [hnr_val, hslv]; omega
            tailClean := fun _ b hge hb => by
              have hge_old : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ b := by
                have hle_nr : (ss.val[idx.val]'hidx_vl).reach.val ≤ newReach.val := by
                  rw [hnr_val, hslv]; exact Nat.le_max_left _ _
                have : ceilDiv8 (ss.val[idx.val]'hidx_vl).reach.val ≤ ceilDiv8 newReach.val := by
                  unfold ceilDiv8; omega
                exact Nat.le_trans this hge
              exact hwas.tailClean hne_free b hge_old hb
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free },
          fun h => absurd rfl h⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact (hswfs i hi).toExc _
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx
        have hjne : j ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at hacti ⊢
        rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne (by rw [← hslv]; exact hacti) hactj
      · by_cases hjidx : j = idx.val
        · subst hjidx
          rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_self] at hactj ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti (by rw [← hslv]; exact hactj)
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  exact ⟨r', ss', hdo_eq, hwf', rfl, rfl, rfl, rfl, rfl, hss'_ref, hss'_len,
    fun h => ⟨newReach, by rw [← hslv]; exact hnr_val, by rw [hss'_val]; simp only [newSl, newReach, hslv]⟩⟩

theorem slotTotalOk_reach {dm : Nat} {sl : reasm.Slot} {nr : Usize} {e : Nat}
    (hok : SlotTotalOk dm sl) (hnr : nr.val = max sl.reach.val e)
    (hfit : sl.total = reasm.UNKNOWN ∨ e ≤ sl.total.val) :
    SlotTotalOk dm { sl with reach := nr } := by
  intro hne
  rcases hok hne with hu | ⟨_, htle⟩
  · exact Or.inl hu
  · rcases hfit with hu | hend
    · exact Or.inl hu
    · exact Or.inr ⟨by show nr.val ≤ sl.total.val; rw [hnr]; omega, htle⟩

/-- Specification of `reasm.Reassembly.place` without the bound of the slot's end: the result is `ReasmWfExc`,
well-formed except that the slot's `total` may lie below its new `reach`. -/
theorem reasm_place_exc_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    :
    ∃ (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.place mem r idx start data overlaps = ok (placed, r') ∧
      ReasmWfExc mem r' idx.val ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
      (data.length = 0 → placed = .In ∧ r'.memory = r.memory ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          ss'.length = ss.length ∧
          ∀ (h : idx.val < ss.val.length),
            let sl := ss.val[idx.val]'h
            ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
      (0 < data.length →
        ∀ ss bs ss' bs',
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
          (placed = .Overlap ↔
            overlaps = .Refused ∧
            ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
              bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8) ∧
          (placed = .Overlap → r' = r) ∧
          (placed = .In →
            ss'.length = ss.length ∧ bs'.length = bs.length ∧
            (∀ (h : idx.val < ss.val.length),
              let sl := ss.val[idx.val]'h
              ∃ newReach : Usize,
                newReach.val = max sl.reach.val (start.val + data.length) ∧
                ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
            (∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
              bs'.val[p]? = bs.val[p]?) ∧
            (∀ pos < r.data_max.val,
              bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
                if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
                else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?) ∧
            (∀ b < r.data_max.val / 8,
              bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
                if start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) then some 1#u8
                else bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
            (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
              p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?))) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, _, _⟩ := hwf.memSlices
  have hum := usize_max_ge
  have hdm := hwf.dataMaxBound
  have halign := hwf.dataMaxAligned
  obtain ⟨en, hen, henv⟩ := usize_add_ok start (Slice.len data) (by show start.val + data.length ≤ _; omega)
  have hdl_val : (Slice.len data).val = data.length := rfl
  by_cases hzero : en = start
  · have hdl0 : data.length = 0 := by
      have : en.val = start.val := congrArg UScalar.val hzero
      rw [henv, hdl_val] at this; omega
    obtain ⟨r', ss', hdo, hwf', hcnt', hdm', hhold', hearl', hmem', hss', hlen', hupd⟩ :=
      place_empty_step mem r ss idx start data hwf hss hidx (hgath ss hss)
        hdl0 hfit
    refine ⟨.In, r', ?_, hwf', hcnt', hdm', hhold', hearl', fun _ => ⟨rfl, hmem', ?_⟩, fun hpos => by omega⟩
    · unfold reasm.Reassembly.place
      simp only [hen, bind_ok, hzero, ↓reduceIte]
      exact hdo
    · intro ss1 ss1' h1 h1'
      rw [hss, Result.ok.injEq] at h1; subst h1
      rw [hss', Result.ok.injEq] at h1'; subst h1'
      exact ⟨hlen', hupd⟩
  · have hdl_pos : 0 < data.length := by
      have : en.val ≠ start.val := fun e => hzero (UScalar.eq_of_val_eq e)
      rw [henv, hdl_val] at this; omega
    have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
    have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
    have hbs_max : bs.length ≤ Usize.max := bs.property
    have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
        slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
      unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
    obtain ⟨first, hfirst, hfirstv⟩ := usize_div8_ok start
    obtain ⟨last, hlast, hlastv⟩ := ceilDiv8_spec en
    have hlastv' : last.val = ceilDiv8 (start.val + data.length) := by rw [hlastv, henv]; rfl
    have hfl_le : first.val ≤ last.val ∧ last.val ≤ r.data_max.val / 8 := by
      rw [hfirstv, hlastv']; unfold ceilDiv8; omega
    obtain ⟨i1, hi1, hi1v⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok i1 reasm.HEAD (by rw [hi1v, head_val]; omega)
    obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i2 r.data_max (by rw [hi2v, hi1v, head_val]; omega)
    have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
      unfold slotBlocksOff; rw [hblocksv, hi2v, hi1v, head_val]
    cases overlaps with
    | Allowed =>
      obtain ⟨r', ss', bs', hdo, hwf', hcnt', hdm', hhold', hearl', hss', hbs',
        hss'_len, hbs'_len, hsl_upd, hhdr, hdat, hblk, hoth⟩ :=
        place_write_step mem r ss bs idx start en blocks first last data hwf hss hbs hidx
          (hgath ss hss) (by rw [henv]; rfl) hdl_pos hfit hblocksv' hfirstv hlastv'
      refine ⟨.In, r', ?_, hwf', hcnt', hdm', hhold', hearl', fun h0 => by omega, ?_⟩
      · unfold reasm.Reassembly.place
        simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, bind_ok, Bool.false_eq_true]
        simpa only [hi1, hi2, bind_ok] using hdo
      · intro _ ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hbs, Result.ok.injEq] at hb1; subst hb1
        rw [hss', Result.ok.injEq] at h1'; subst h1'
        rw [hbs', Result.ok.injEq] at hb1'; subst hb1'
        refine ⟨⟨(fun h => nomatch h), fun h => nomatch h.1⟩, (fun h => nomatch h), fun _ => ?_⟩
        refine ⟨hss'_len, hbs'_len, fun h => ?_, hhdr, hdat, ?_, hoth⟩
        · obtain ⟨hnr, hset⟩ := hsl_upd h
          exact ⟨_, hnr, hset⟩
        · intro b hb; rw [hblk b hb, hfirstv, hlastv']
    | Refused =>
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok blocks first (by rw [hblocksv']; unfold slotBlocksOff; omega)
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok blocks last (by rw [hblocksv']; unfold slotBlocksOff; omega)
      obtain ⟨s1, hs1, hs1v, hs1l⟩ := slice_range_index_ok bs i3 i4
        (by rw [hi3v, hi4v]; omega) (by rw [hi4v, hblocksv']; unfold slotBlocksOff; omega)
      have hs1_room : s1.length + 8 ≤ Usize.max := by rw [hs1l, hi4v, hi3v]; omega
      obtain ⟨b1, hb1, hb1iff⟩ := any_marked_spec s1 hs1_room
      have h01 := (hswfs idx.val hidx).blocks01
      have hov_iff : b1 = true ↔ ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
          bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8 := by
        rw [hb1iff]
        constructor
        · rintro ⟨j, hj, hjne⟩
          have hj' : j < last.val - first.val := by rw [hs1l, hi4v, hi3v] at hj; omega
          have hge : first.val + j < r.data_max.val / 8 := by omega
          have hget : s1.val[j]? = bs.val[slotBlocksOff r.data_max.val idx.val + (first.val + j)]? := by
            rw [hs1v, List.getElem?_slice i3.val i4.val j bs.val ⟨by simp only [Slice.length] at hsb_bound; rw [hi4v, hblocksv']; unfold slotBlocksOff; omega, by rw [hi3v, hi4v]; omega⟩]
            congr 1; rw [hi3v, hblocksv']; omega
          rw [hget] at hjne
          rcases h01 (first.val + j) hge with h0 | h1
          · exact absurd h0 hjne
          · exact ⟨first.val + j, by rw [← hfirstv]; omega, by rw [← hlastv']; omega, h1⟩
        · rintro ⟨b, hb1', hb2', hbm⟩
          refine ⟨b - first.val, by rw [hs1l, hi4v, hi3v]; omega, ?_⟩
          have hget : s1.val[b - first.val]? = bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
            rw [hs1v, List.getElem?_slice i3.val i4.val (b - first.val) bs.val ⟨by simp only [Slice.length] at hsb_bound; rw [hi4v, hblocksv']; unfold slotBlocksOff; omega, by rw [hi3v, hi4v]; omega⟩]
            congr 1; rw [hi3v, hblocksv']; omega
          rw [hget, hbm]
          intro heq
          exact u8_zero_ne_one.symm (Option.some.inj heq)
      cases hb1_val : b1 with
      | true =>
        refine ⟨.Overlap, r, ?_, hwf.toExc _, rfl, rfl, rfl, rfl, fun h0 => by omega, ?_⟩
        · unfold reasm.Reassembly.place
          simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, hbs, hi3, hi4, hs1,
            hb1, hb1_val, bind_ok]
        · intro _ ss1 bs1 ss1' bs1' h1 hbm1 h1' hbm1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hbs, Result.ok.injEq] at hbm1; subst hbm1
          refine ⟨⟨fun _ => ⟨rfl, hov_iff.mp hb1_val⟩, fun _ => rfl⟩, fun _ => rfl, fun h => by cases h⟩
      | false =>
        obtain ⟨r', ss', bs', hdo, hwf', hcnt', hdm', hhold', hearl', hss', hbs',
          hss'_len, hbs'_len, hsl_upd, hhdr, hdat, hblk, hoth⟩ :=
          place_write_step mem r ss bs idx start en blocks first last data hwf hss hbs hidx
            (hgath ss hss) (by rw [henv]; rfl) hdl_pos hfit hblocksv' hfirstv hlastv'
        have hdo' : (do
            let i5 ← reasm.Reassembly.base mem r idx
            let i6 ← i5 + reasm.HEAD
            let data_at ← i6 + start
            let (s2, as_mut_back) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut r.memory
            let i7 := Slice.len data
            let i8 ← data_at + i7
            let (s3, index_mut_back) ←
              core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s2
                { start := data_at, «end» := i8 }
            let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 data
            let s5 := index_mut_back s4
            let t := as_mut_back s5
            let (s6, as_mut_back1) ← mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut t
            let (s7, index_mut_back1) ←
              core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s6
                { start := i3, «end» := i4 }
            let s8 ← core.slice.Slice.fill core.clone.CloneU8 s7 1#u8
            let (s9, as_mut_back2) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots
            let (slot, index_mut_back2) ← Slice.index_mut_usize s9 idx
            if en > slot.reach then
              ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 { slot with reach := en }) })
            else
              ok (reasm.Placed.In, { r with memory := as_mut_back1 (index_mut_back1 s8), slots := as_mut_back2 (index_mut_back2 slot) })) = ok (reasm.Placed.In, r') := by
          simpa only [hi3, hi4, bind_ok] using hdo
        refine ⟨.In, r', ?_, hwf', hcnt', hdm', hhold', hearl', fun h0 => by omega, ?_⟩
        · unfold reasm.Reassembly.place
          simp only [hen, hzero, ↓reduceIte, hfirst, hlast, hi1, hi2, hblocks, hbs, hi3, hi4, hs1,
            hb1, hb1_val, Bool.false_eq_true, bind_ok]
          simpa only [hi1, hi2, bind_ok] using hdo'
        · intro _ ss1 bs1 ss1' bs1' h1 hbm1 h1' hbm1'
          rw [hss, Result.ok.injEq] at h1; subst h1
          rw [hbs, Result.ok.injEq] at hbm1; subst hbm1
          rw [hss', Result.ok.injEq] at h1'; subst h1'
          rw [hbs', Result.ok.injEq] at hbm1'; subst hbm1'
          refine ⟨⟨(fun h => nomatch h), fun ⟨_, hex⟩ => by
            have := hov_iff.mpr hex; rw [hb1_val] at this; cases this⟩,
            (fun h => nomatch h), fun _ => ?_⟩
          refine ⟨hss'_len, hbs'_len, fun h => ?_, hhdr, hdat, ?_, hoth⟩
          · obtain ⟨hnr, hset⟩ := hsl_upd h
            exact ⟨_, hnr, hset⟩
          · intro b hb; rw [hblk b hb, hfirstv, hlastv']


/-- Full specification of `reasm.Reassembly.place`. -/
theorem reasm_place_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx start : Usize) (data : Slice U8) (overlaps : reasm.Overlaps)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hfit : start.val + data.length ≤ r.data_max.val)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering)
    (htot_fit : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).total = reasm.UNKNOWN ∨ start.val + data.length ≤ (ss.val[idx.val]'h).total.val) :
    ∃ (placed : reasm.Placed) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      reasm.Reassembly.place mem r idx start data overlaps = ok (placed, r') ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
      (data.length = 0 → placed = .In ∧ r'.memory = r.memory ∧
        ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          ss'.length = ss.length ∧
          ∀ (h : idx.val < ss.val.length),
            let sl := ss.val[idx.val]'h
            ∃ newReach : Usize, newReach.val = max sl.reach.val start.val ∧
              ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
      (0 < data.length →
        ∀ ss bs ss' bs',
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
          (placed = .Overlap ↔
            overlaps = .Refused ∧
            ∃ b, start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) ∧
              bs.val[slotBlocksOff r.data_max.val idx.val + b]? = some 1#u8) ∧
          (placed = .Overlap → r' = r) ∧
          (placed = .In →
            ss'.length = ss.length ∧ bs'.length = bs.length ∧
            (∀ (h : idx.val < ss.val.length),
              let sl := ss.val[idx.val]'h
              ∃ newReach : Usize,
                newReach.val = max sl.reach.val (start.val + data.length) ∧
                ss'.val = ss.val.set idx.val { sl with reach := newReach }) ∧
            (∀ p, slotBase r.data_max.val idx.val ≤ p → p < slotBase r.data_max.val idx.val + 128 →
              bs'.val[p]? = bs.val[p]?) ∧
            (∀ pos < r.data_max.val,
              bs'.val[slotBase r.data_max.val idx.val + 128 + pos]? =
                if start.val ≤ pos ∧ pos < start.val + data.length then data.val[pos - start.val]?
                else bs.val[slotBase r.data_max.val idx.val + 128 + pos]?) ∧
            (∀ b < r.data_max.val / 8,
              bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
                if start.val / 8 ≤ b ∧ b < ceilDiv8 (start.val + data.length) then some 1#u8
                else bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
            (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
              p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?))) := by
  obtain ⟨placed, r', hp, hwfx, hcnt, hdm, hhold, hearl, h0, hpos⟩ :=
    reasm_place_exc_spec mem r idx start data overlaps hwf hidx hfit hgath
  refine ⟨placed, r', hp, ?_, hcnt, hdm, hhold, hearl, h0, hpos⟩
  obtain ⟨ss, bs, hss, hbs, hcnt0, hblen, hswfs, _, _⟩ := hwf.memSlices
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt0; omega
  have hok0 : SlotTotalOk r.data_max.val (ss.val[idx.val]'hidx_vl) := (hswfs idx.val hidx).totalBound
  have hfit0 := htot_fit ss hss hidx_vl
  refine hwfx.toWf ?_
  intro ss' hss' hl
  rw [hdm]
  obtain ⟨ss2, bs', hss2, hbs', _⟩ := hwfx.memSlices
  have hss2_eq : ss2 = ss' := by
    have := hss2.symm.trans hss'
    rw [Result.ok.injEq] at this
    exact this
  subst hss2_eq
  by_cases hd0 : data.length = 0
  · obtain ⟨_, _, hupd⟩ := h0 hd0
    obtain ⟨_, hset⟩ := hupd ss ss2 hss hss'
    obtain ⟨nr, hnr, hset'⟩ := hset hidx_vl
    have hget : ss2.val[idx.val]'hl = { ss.val[idx.val]'hidx_vl with reach := nr } := by
      simp only [hset', List.getElem_set_self]
    rw [hget]
    exact slotTotalOk_reach hok0 hnr (by simpa [hd0] using hfit0)
  · obtain ⟨_, hov_eq, hin⟩ := hpos (by omega) ss bs ss2 bs' hss hbs hss' hbs'
    cases placed with
    | Overlap =>
      have hr := hov_eq rfl
      subst hr
      have hss_eq : ss2 = ss := by
        have := hss'.symm.trans hss
        rw [Result.ok.injEq] at this
        exact this
      subst hss_eq
      exact hok0
    | In =>
      obtain ⟨_, _, hset, _⟩ := hin rfl
      obtain ⟨nr, hnr, hset'⟩ := hset hidx_vl
      have hget : ss2.val[idx.val]'hl = { ss.val[idx.val]'hidx_vl with reach := nr } := by
        simp only [hset', List.getElem_set_self]
      rw [hget]
      exact slotTotalOk_reach hok0 hnr hfit0

/-- Block-table overlap implies RFC `Host.Overlap` (no false positives for `Overlaps.Refused`). -/
theorem place_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (hfit : g.finish ≤ dataMax) (halign : dataMax % 8 = 0)
    (hblk : ∃ b, g.start / 8 ≤ b ∧ b < ceilDiv8 g.finish ∧
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8) :
    ∃ f ∈ q.fragments, Overlap g f := by
  obtain ⟨_, _, hfrags, hblks, _⟩ := hm.gathering hg
  obtain ⟨b, hb1, hb2, hmarked⟩ := hblk
  have hblt : b < dataMax / 8 := by unfold ceilDiv8 at hb2; omega
  obtain ⟨f, hf, hfpos, hfb1, hfb2⟩ := (hblks b hblt).mp hmarked
  have hf8 := (hfrags f hf).2.1
  have hg_lo : g.start ≤ 8 * b := by omega
  have hg_hi : 8 * b < g.finish := by unfold ceilDiv8 at hb2; omega
  have hf_lo : f.start ≤ 8 * b := by omega
  have hf_hi : 8 * b < f.finish := by unfold ceilDiv8 at hfb2; omega
  exact ⟨f, hf, Or.inl ⟨hpos, hfpos, by omega, by omega⟩⟩

/-- No marked blocks in `[g.start / 8 .. ceilDiv8 g.finish)` implies `g` does not overlap
any existing non-empty fragment in `q.fragments` (no false negatives for non-empty fragments). -/
theorem place_no_overlap_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (g : Fragment) (hstart8 : g.start % 8 = 0) (hpos : g.start < g.finish)
    (halign : dataMax % 8 = 0)
    (hnone : ∀ b, g.start / 8 ≤ b → b < ceilDiv8 g.finish →
      bs.val[slotBlocksOff dataMax i + b]? ≠ some 1#u8) :
    ∀ f ∈ q.fragments, f.start < f.finish → ¬ (g.start < f.finish ∧ f.start < g.finish) := by
  obtain ⟨_, _, hfrags, hblks, _⟩ := hm.gathering hg
  intro f hf hfpos ⟨h1, h2⟩
  have hf8 := (hfrags f hf).2.1
  have hffin := (hfrags f hf).2.2.1
  let pos := max g.start f.start
  have hpos8 : pos % 8 = 0 := by
    dsimp only [pos]; rw [Nat.max_def]; split_ifs <;> omega
  let b := pos / 8
  have hb_lt_dm : b < dataMax / 8 := by dsimp only [b, pos]; omega
  have hb_g1 : g.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_g2 : b < ceilDiv8 g.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  have hb_f1 : f.start / 8 ≤ b := by dsimp only [b, pos]; omega
  have hb_f2 : b < ceilDiv8 f.finish := by unfold ceilDiv8; dsimp only [b, pos]; omega
  exact hnone b hb_g1 hb_g2 ((hblks b hb_lt_dm).mpr ⟨f, hf, hfpos, hb_f1, hb_f2⟩)

/-! ### `keep_headers` -/

theorem reasm_keep_headers_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (idx : Usize) (headers : Slice U8)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hhdr_le : headers.length ≤ 128)
    (hgath : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Gathering) :
    ∃ r', reasm.Reassembly.keep_headers mem r idx headers = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ss'.length = ss.length ∧ bs'.length = bs.length ∧
        (∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with head := Slice.len headers }) ∧
        slotHeadBytes bs' r.data_max.val idx.val headers.length = headers.val ∧
        (∀ p, slotBase r.data_max.val idx.val + 128 ≤ p → p < slotBase r.data_max.val (idx.val + 1) →
          bs'.val[p]? = bs.val[p]?) ∧
        (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
          p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨en, hen, henv⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  have hhdr_len_val : (Slice.len headers).val = headers.length := rfl
  obtain ⟨st, hst, hstv⟩ := usize_sub_ok en (Slice.len headers) (by rw [henv, hbiv, head_val, hhdr_len_val]; omega)
  obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨s1, idxBackB, hidxB, _, hs1l, hidxBackB⟩ := slice_range_index_mut_ok bs st en
    (by rw [hstv]; omega) (by rw [henv, hbiv, head_val]; omega)
  have hcopy_len : s1.length = headers.length := by
    rw [hs1l, hstv, hhdr_len_val, henv, hbiv, head_val]; omega
  have hcopy := slice_copy_u8_ok s1 headers hcopy_len
  let bs' := idxBackB headers
  have hbs'_eq : bs' = bs.setSlice! st.val headers.val := hidxBackB headers
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
  have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
    hrefB bs' hbs'_len
  have hstv' : st.val = slotBase r.data_max.val idx.val + 128 - headers.length := by
    rw [hstv, henv, hbiv, head_val, hhdr_len_val]
  have hhead_ok : slotHeadBytes bs' r.data_max.val idx.val headers.length = headers.val := by
    unfold slotHeadBytes
    have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
    apply List.ext_getElem
    · rw [List.slice_length]
      show min (bs'.val.length - _) (_ - _) = headers.length; omega
    · intro k hk1 hk2
      have hk_lt : k < headers.length := hk2
      have hlen_bs' : slotBase r.data_max.val idx.val + 128 ≤ bs'.val.length := by omega
      have hget := List.getElem?_slice (slotBase r.data_max.val idx.val + 128 - headers.length)
        (slotBase r.data_max.val idx.val + 128) k bs'.val ⟨hlen_bs', by omega⟩
      rw [List.getElem?_eq_getElem hk1] at hget
      have hget_rhs : bs'.val[slotBase r.data_max.val idx.val + 128 - headers.length + k]? =
          (bs.val.setSlice! st.val headers.val)[st.val + k]? := by
        rw [hbs'_eq, Slice.setSlice!_val, ← hstv']
      rw [hget_rhs] at hget
      have hmid : st.val ≤ st.val + k ∧ st.val + k - st.val < headers.val.length ∧ st.val + k < bs.val.length := by
        show st.val ≤ st.val + k ∧ st.val + k - st.val < headers.length ∧ st.val + k < bs.length
        rw [hstv']; omega
      rw [List.setSlice!_getElem?_middle bs.val headers.val st.val _ hmid,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk2] at hget
      exact Option.some.inj hget
  have htail_eq : ∀ p, slotBase r.data_max.val idx.val + 128 ≤ p →
      p < slotBase r.data_max.val (idx.val + 1) → bs'.val[p]? = bs.val[p]? := by
    intro p hp1 _
    rw [hbs'_eq, Slice.setSlice!_val]
    apply List.setSlice!_getElem?_suffix
    show st.val + headers.length ≤ p; rw [hstv']; omega
  have hother_mem : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
      p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
    intro j hjne p hp1 hp2
    rw [hbs'_eq]
    exact setSlice_preserves_other_slot hjne
      (by rw [hstv']; omega)
      (by show st.val + headers.length ≤ slotBase r.data_max.val (idx.val + 1); rw [hstv']; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let newSl : reasm.Slot := { sl with head := Slice.len headers }
  let ss' := ss.set idx newSl
  have hss'_val : ss'.val = ss.val.set idx.val newSl := Slice.set_val_eq ss idx newSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  have hph_sl : sl.phase = .Gathering := by rw [hslv]; exact hgath ss hss hidx_vl
  have hne_free : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by rw [hgath ss hss hidx_vl]; intro h; cases h
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { r with memory := backB bs', slots := backS ss' }
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := hwf.holdingBound
        memSlices := ⟨ss', bs', hss'_ref, hbs'_ref, by rw [hss'_len]; exact hcnt,
          by rw [hbs'_len]; exact hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        have hblk_same : ∀ b < r.data_max.val / 8,
            bs'.val[slotBlocksOff r.data_max.val idx.val + b]? = bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
          intro b hb
          exact htail_eq _ (by unfold slotBlocksOff; omega)
            (by unfold slotBlocksOff slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega)
        exact
          { blocks01 := fun b hb => by rw [hblk_same b hb]; exact hwas.blocks01 b hb
            freeClean := fun hf => by change sl.phase = .Free at hf; rw [hph_sl] at hf; cases hf
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun _ => hhdr_le
            zeroBound := fun _ => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound hne_free
            totalBound := fun _ => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound hne_free
            tailClean := fun _ b hge hb => by
              rw [hblk_same b hb]
              exact hwas.tailClean hne_free b (by rw [← hslv]; exact hge) hb
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hne_free }
      · rw [List.getElem_set_ne (Ne.symm heq)]
        exact slotWf_of_mem_eq halign (hother_mem i heq) (hswfs i hi)
    · intro i hi
      dsimp only [r'] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val newSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; show sl.phase = .Held ↔ _; rw [hslv]; exact hheld idx.val hidx
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hheld i hi
    · intro i j hi hj hne hacti hactj
      dsimp only [r'] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val newSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx
        have hjne : j ≠ idx.val := Ne.symm hne
        rw [List.getElem_set_self] at hacti ⊢
        rw [List.getElem_set_ne (Ne.symm hjne)] at hactj ⊢
        show sl.key ≠ _; rw [hslv]; exact huniq idx.val j hidx hj hne (by rw [← hslv]; exact hacti) hactj
      · by_cases hjidx : j = idx.val
        · subst hjidx
          rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_self] at hactj ⊢
          show _ ≠ sl.key; rw [hslv]; exact huniq i idx.val hi hidx hne hacti (by rw [← hslv]; exact hactj)
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  refine ⟨r', ?_, hwf', rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.keep_headers
    rw [hbi, bind_ok, hen, bind_ok]
    show (Std.bind (en - Slice.len headers) _) = _
    rw [hst, bind_ok, hmutB, bind_ok]
    show (Std.bind (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) bs { start := st, «end» := en }) _) = _
    rw [hidxB, bind_ok]
    show (Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 headers) _) = _
    rw [hcopy, bind_ok, hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show ok { r with memory := backB (idxBackB headers), slots := backS (idxBackS { sl with head := Slice.len headers }) } = ok r'
    rw [hidxBackS]
  · intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hbs, Result.ok.injEq] at hb1; subst hb1
    rw [hss'_ref, Result.ok.injEq] at h1'; subst h1'
    rw [hbs'_ref, Result.ok.injEq] at hb1'; subst hb1'
    refine ⟨hss'_len, hbs'_len, fun h => ?_, hhead_ok, htail_eq, hother_mem⟩
    rw [hss'_val]; simp only [newSl, hslv]

/-! ### `complete` -/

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
          ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff r.data_max.val idx.val + blk]? = some 1#u8) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, _, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  by_cases hhd0 : sl.head = 0#usize
  · refine ⟨hidx_vl, false, ?_, ?_⟩
    · unfold reasm.Reassembly.complete
      simp only [hss, hsl, bind_ok, hhd0, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and]
      intro hne; exact absurd (by rw [← hslv, hhd0]; scalar_tac) hne
  · have hhd_ne : sl.head.val ≠ 0 := fun e => hhd0 (UScalar.eq_of_val_eq (by rw [e]; scalar_tac))
    by_cases htotu : sl.total = reasm.UNKNOWN
    · refine ⟨hidx_vl, false, ?_, ?_⟩
      · unfold reasm.Reassembly.complete
        simp only [hss, hsl, bind_ok, hhd0, htotu, ↓reduceIte]
      · simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hne; exact absurd (by rw [← hslv, htotu]) hne
    · have hnf := hnotfree ss hss hidx_vl
      have htot_le : sl.total.val ≤ r.data_max.val := by
        rcases (hswfs idx.val hidx).totalBound hnf with hu | ⟨_, hle⟩
        · exact absurd (by rw [hslv]; exact hu) htotu
        · rw [hslv]; exact hle
      have hdm := hwf.dataMaxBound
      have halign := hwf.dataMaxAligned
      have hum := usize_max_ge
      have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
      have hceil_tot : ceilDiv8 sl.total.val ≤ r.data_max.val / 8 := by unfold ceilDiv8; omega
      have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
      have hbs_max : bs.length ≤ Usize.max := bs.property
      have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
          slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
        unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
      obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm (by unfold slotBase at hmul_eq; omega)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
      obtain ⟨blocks, hblocks, hblocksv⟩ := usize_add_ok i1 r.data_max (by rw [hi1v, hbiv, head_val]; omega)
      have hblocksv' : blocks.val = slotBlocksOff r.data_max.val idx.val := by
        unfold slotBlocksOff; rw [hblocksv, hi1v, hbiv, head_val]
      obtain ⟨i2, hi2, hi2v⟩ := ceilDiv8_spec sl.total
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok blocks i2 (by rw [hblocksv', hi2v]; unfold slotBlocksOff; omega)
      obtain ⟨s2, hs2, hs2v, hs2l⟩ := slice_range_index_ok bs blocks i3
        (by rw [hi3v]; omega) (by rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega)
      have hs2_len_eq : s2.length = ceilDiv8 sl.total.val := by rw [hs2l, hi3v, hi2v]; omega
      have hs2_room : s2.length + 8 ≤ Usize.max := by rw [hs2_len_eq]; omega
      have hs2_01 : ∀ j < s2.length, s2.val[j]? = some 0#u8 ∨ s2.val[j]? = some 1#u8 := by
        intro j hj
        have hj' : j < ceilDiv8 sl.total.val := by omega
        have hget : s2.val[j]? = bs.val[slotBlocksOff r.data_max.val idx.val + j]? := by
          rw [hs2v, List.getElem?_slice blocks.val i3.val j bs.val
            ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
             by rw [hi3v, hi2v]; omega⟩]
          congr 1; rw [hblocksv']
        rw [hget]
        exact (hswfs idx.val hidx).blocks01 j (by omega)
      obtain ⟨b, hb, hbiff⟩ := all_marked_spec s2 hs2_room hs2_01
      refine ⟨hidx_vl, b, ?_, ?_⟩
      · unfold reasm.Reassembly.complete
        simp only [hss, hsl, hhd0, htotu, ↓reduceIte, hbi, hi1, hblocks, hbs, hi2, hi3, hs2, hb, bind_ok]
      · rw [hbiff, hs2_len_eq]
        constructor
        · intro hall
          refine ⟨by rw [← hslv]; exact hhd_ne, by rw [← hslv]; exact htotu, ?_⟩
          intro blk hblk
          rw [← hslv] at hblk
          have h1 := hall blk hblk
          have hget : s2.val[blk]? = bs.val[slotBlocksOff r.data_max.val idx.val + blk]? := by
            rw [hs2v, List.getElem?_slice blocks.val i3.val blk bs.val
              ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
               by rw [hi3v, hi2v]; omega⟩]
            congr 1; rw [hblocksv']
          rw [← hget]; exact h1
        · rintro ⟨_, _, hall⟩ blk hblk
          have hget : s2.val[blk]? = bs.val[slotBlocksOff r.data_max.val idx.val + blk]? := by
            rw [hs2v, List.getElem?_slice blocks.val i3.val blk bs.val
              ⟨by simp only [Slice.length] at hsb_bound; rw [hi3v, hblocksv', hi2v]; unfold slotBlocksOff; omega,
               by rw [hi3v, hi2v]; omega⟩]
            congr 1; rw [hblocksv']
          rw [hget]
          exact hall blk (by rw [← hslv]; exact hblk)

/-- Semantic bridge for `complete`: when a `Gathering` slot matching `(k, q)` reports
complete, `Finished q sl.total.val z` and `Reassembles q.fragments sl.total.val` hold
for the slot's data octets. -/
theorem reasm_complete_rfc {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (halign : dataMax % 8 = 0) (hblen : slotBase dataMax (i + 1) ≤ bs.val.length)
    (hhd : sl.head.val ≠ 0) (htot : sl.total ≠ reasm.UNKNOWN) (htot_le : sl.total.val ≤ dataMax)
    (hall : ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff dataMax i + blk]? = some 1#u8) :
    ∃ z, Finished q sl.total.val z ∧
      Reassembles q.fragments sl.total.val (wire (slotDataBytes bs dataMax i sl.total.val)) := by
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
    have hblk_dm : blk < dataMax / 8 := by unfold ceilDiv8 at hblk_lt; omega
    obtain ⟨f, hf, _, hfb1, hfb2⟩ := (hblks blk hblk_dm).mp (hall blk hblk_lt)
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
  have hdata_end : slotBase dataMax i + 128 + sl.total.val ≤ bs.val.length := by
    have : slotBase dataMax (i + 1) = slotBase dataMax i + 128 + dataMax + dataMax / 8 := by
      unfold slotBase slotBytesNat ceilDiv8; rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hreasm : Reassembles q.fragments sl.total.val (wire (slotDataBytes bs dataMax i sl.total.val)) := by
    refine ⟨?_, ?_⟩
    · rw [wire_length]; unfold slotDataBytes; rw [List.slice_length]; omega
    · intro pos byte hget
      have hpos : pos < sl.total.val := by
        have hlt := List.getElem?_eq_some_iff.mp hget
        obtain ⟨h1, _⟩ := hlt
        rw [wire_length] at h1; unfold slotDataBytes at h1; rw [List.slice_length] at h1; omega
      obtain ⟨f, hf, u, hu, hfb⟩ := hdat pos (hcov pos hpos)
      have hget_u : (slotDataBytes bs dataMax i sl.total.val)[pos]? = some u := by
        unfold slotDataBytes
        rw [List.getElem?_slice _ _ _ _ ⟨hdata_end, by omega⟩]
        exact hu
      have hget_w : (wire (slotDataBytes bs dataMax i sl.total.val))[pos]? =
          some (UInt8.ofBitVec u.bv) := by
        simp only [wire, List.getElem?_map, hget_u, Option.map_some]
      rw [hget_w] at hget
      cases hget
      exact ⟨f, hf, hfb⟩
  exact ⟨z, hfin, hreasm⟩

/-- The converse of `reasm_complete_rfc`: when `Reasm::complete` says no, the entry is not finished. -/
theorem reasm_incomplete_unfinished {cfg : HostConfig} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs i sl k q) (hg : sl.phase = .Gathering)
    (halign : dataMax % 8 = 0) (htot_le : sl.total ≠ reasm.UNKNOWN → sl.total.val ≤ dataMax)
    (hnot : ¬ (sl.head.val ≠ 0 ∧ sl.total ≠ reasm.UNKNOWN ∧
      ∀ blk < ceilDiv8 sl.total.val, bs.val[slotBlocksOff dataMax i + blk]? = some 1#u8)) :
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
  have hle := htot_le htot_ne
  unfold ceilDiv8 at hblk
  have hpos : blk * 8 < n' := by omega
  obtain ⟨f, hf, hlo, hhi⟩ := hcov (blk * 8) hpos
  have hblk_dm : blk < dataMax / 8 := by omega
  exact (hblks blk hblk_dm).mpr ⟨f, hf, by omega, by omega, by unfold ceilDiv8; omega⟩

/-! ### `unit` and `unit_mut` -/

theorem reasm_unit_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8),
        let sl := ss.val[idx.val]'h
        let len := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val
        reasm.Reassembly.unit mem r idx = ok u ∧
        u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val len ∧
        u.val = slotHeadBytes bs r.data_max.val idx.val sl.head.val ++
          slotDataBytes bs r.data_max.val idx.val len ∧
        u.length = sl.head.val + len := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, _, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  have hnf := hnotfree ss hss hidx_vl
  have hsw := hswfs idx.val hidx
  have hhd_le : sl.head.val ≤ 128 := by rw [hslv]; exact hsw.headBound hnf
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  let lenU : Usize := if sl.total = reasm.UNKNOWN then sl.reach else sl.total
  have hlenU_ok : (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total) = ok lenU := by
    dsimp only [lenU]; split_ifs <;> rfl
  have hlenU_val : lenU.val = if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then
      (ss.val[idx.val]'hidx_vl).reach.val else (ss.val[idx.val]'hidx_vl).total.val := by
    dsimp only [lenU]; rw [← hslv]; split_ifs <;> rfl
  have hlenU_le : lenU.val ≤ r.data_max.val := by
    dsimp only [lenU]
    split_ifs with hu
    · rw [hslv]; exact hsw.reachBound
    · rcases hsw.totalBound hnf with hu' | ⟨_, hle⟩
      · exact absurd (by rw [hslv]; exact hu') hu
      · rw [hslv]; exact hle
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  obtain ⟨st, hst, hstv⟩ := usize_sub_ok i1 sl.head (by rw [hi1v, hbiv, head_val]; omega)
  obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok i1 lenU (by rw [hi1v, hbiv, head_val]; omega)
  obtain ⟨u, hu, huv, hul⟩ := slice_range_index_ok bs st i3
    (by rw [hstv, hi3v]; omega) (by rw [hi3v, hi1v, hbiv, head_val]; omega)
  have hstv' : st.val = slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val := by
    rw [hstv, hi1v, hbiv, head_val, hslv]
  have hi3v' : i3.val = slotBase r.data_max.val idx.val + 128 + lenU.val := by
    rw [hi3v, hi1v, hbiv, head_val]
  refine ⟨hidx_vl, u, ?_, ?_, ?_, ?_⟩
  · unfold reasm.Reassembly.unit
    simp only [hss, hsl, hbi, hi1, hst, hlenU_ok, hbs, hi3, hu, bind_ok]
  · unfold slotUnitBytes
    rw [huv, hstv', hi3v', hlenU_val]
  · rw [huv, hstv', hi3v', hlenU_val]
    exact slotUnitBytes_eq_append bs r.data_max.val idx.val _ _
      (by rw [← hslv]; exact hhd_le)
      (by simp only [Slice.length] at hsb_bound; rw [← hlenU_val]; omega)
  · rw [hul, hi3v', hstv', hlenU_val]
    have : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
    omega

theorem reasm_unit_mut_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8)
        (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let sl := ss.val[idx.val]'h
        let len := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val
        reasm.Reassembly.unit_mut mem r idx = ok (u, back) ∧
        u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val len ∧
        u.length = sl.head.val + len ∧
        ∀ (u' : Slice U8), u'.length = u.length →
          let r' := back u'
          ReasmWf mem r' ∧
          r'.slots = r.slots ∧ r'.count = r.count ∧ r'.data_max = r.data_max ∧
          r'.holding = r.holding ∧ r'.earliest = r.earliest ∧
          reasm.Reassembly.unit mem r' idx = ok u' ∧
          ∃ bs', mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' ∧
            bs'.length = bs.length ∧
            (∀ b < r.data_max.val / 8,
              bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
                bs.val[slotBlocksOff r.data_max.val idx.val + b]?) ∧
            (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
              p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨sl, hsl, hslv⟩ := slice_index_ok ss idx hidx_sl
  have hnf := hnotfree ss hss hidx_vl
  have hsw := hswfs idx.val hidx
  have hhd_le : sl.head.val ≤ 128 := by rw [hslv]; exact hsw.headBound hnf
  have halign := hwf.dataMaxAligned
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega
  let lenU : Usize := if sl.total = reasm.UNKNOWN then sl.reach else sl.total
  have hlenU_ok : (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total) = ok lenU := by
    dsimp only [lenU]; split_ifs <;> rfl
  have hlenU_val : lenU.val = if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then
      (ss.val[idx.val]'hidx_vl).reach.val else (ss.val[idx.val]'hidx_vl).total.val := by
    dsimp only [lenU]; rw [← hslv]; split_ifs <;> rfl
  have hlenU_le : lenU.val ≤ r.data_max.val := by
    dsimp only [lenU]
    split_ifs with hu
    · rw [hslv]; exact hsw.reachBound
    · rcases hsw.totalBound hnf with hu' | ⟨_, hle⟩
      · exact absurd (by rw [hslv]; exact hu') hu
      · rw [hslv]; exact hle
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hwf.dataMaxBound (by unfold slotBase at hmul_eq; omega)
  obtain ⟨backB, hmutB, hrefB⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨i, hi, hiv⟩ := usize_add_ok bi reasm.HEAD (by rw [hbiv, head_val]; omega)
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok i sl.head (by rw [hiv, hbiv, head_val]; omega)
  obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok i lenU (by rw [hiv, hbiv, head_val]; omega)
  obtain ⟨u, idxBackB, hidxB, huv, hul, hidxBackB⟩ := slice_range_index_mut_ok bs i1 i2
    (by rw [hi1v, hi2v]; omega) (by rw [hi2v, hiv, hbiv, head_val]; omega)
  have hi1v' : i1.val = slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val := by
    rw [hi1v, hiv, hbiv, head_val, hslv]
  have hi2v' : i2.val = slotBase r.data_max.val idx.val + 128 + lenU.val := by
    rw [hi2v, hiv, hbiv, head_val]
  have hul' : u.length = (ss.val[idx.val]'hidx_vl).head.val + lenU.val := by
    rw [hul, hi2v', hi1v']
    have : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
    omega
  let back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    fun s3 => { r with memory := backB (idxBackB s3) }
  refine ⟨hidx_vl, u, back, ?_, ?_, ?_, ?_⟩
  · unfold reasm.Reassembly.unit_mut
    rw [hss, bind_ok, hsl, bind_ok, hbi, bind_ok, hlenU_ok, bind_ok, hmutB, bind_ok]
    show (Std.bind (bi + reasm.HEAD) _) = _
    rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hidxB, bind_ok]
    rfl
  · unfold slotUnitBytes; rw [huv, hi1v', hi2v', hlenU_val]
  · rw [hul', hlenU_val]
  · intro u' hu'len
    let bs' := idxBackB u'
    have hbs'_eq : bs' = bs.setSlice! i1.val u'.val := hidxBackB u'
    have hbs'_len : bs'.length = bs.length := by
      simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
    have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
      hrefB bs' hbs'_len
    have hu'_vlen : u'.val.length = i2.val - i1.val := by
      show u'.length = i2.val - i1.val; rw [hu'len, hul]
    have hblk_same : ∀ b < r.data_max.val / 8,
        bs'.val[slotBlocksOff r.data_max.val idx.val + b]? =
          bs.val[slotBlocksOff r.data_max.val idx.val + b]? := by
      intro b _
      rw [hbs'_eq, Slice.setSlice!_val]
      apply List.setSlice!_getElem?_suffix
      rw [hu'_vlen, hi2v', hi1v']; unfold slotBlocksOff; omega
    have hother_mem : ∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
        p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]? := by
      intro j hjne p hp1 hp2
      rw [hbs'_eq]
      have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
      exact setSlice_preserves_other_slot hjne
        (by rw [hi1v']; omega)
        (by rw [hu'_vlen, hi2v', hi1v']; unfold slotBase slotBytesNat; rw [Nat.add_mul, Nat.one_mul, hceil_dm]; omega) p hp1 hp2
    have hwf' : ReasmWf mem (back u') := by
      refine
        { laws := hwf.laws
          dataMaxBound := hwf.dataMaxBound
          dataMaxAligned := hwf.dataMaxAligned
          holdingBound := hwf.holdingBound
          memSlices := ⟨ss, bs', hss, hbs'_ref, hcnt, by rw [hbs'_len]; exact hblen, ?_, hheld, huniq⟩ }
      intro j hj
      dsimp only [back] at hj
      by_cases heq : j = idx.val
      · subst heq
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := fun b hb => by rw [hblk_same b hb]; exact hwas.blocks01 b hb
            freeClean := fun hf b hb => by rw [hblk_same b hb]; exact hwas.freeClean hf b hb
            reachBound := hwas.reachBound
            headBound := hwas.headBound
            zeroBound := hwas.zeroBound
            totalBound := hwas.totalBound
            tailClean := fun hne b hge hb => by rw [hblk_same b hb]; exact hwas.tailClean hne b hge hb
            keyCanon := hwas.keyCanon }
      · exact slotWf_of_mem_eq halign (hother_mem j heq) (hswfs j hj)
    have hunit_eq : reasm.Reassembly.unit mem (back u') idx = ok u' := by
      obtain ⟨_, uRes, hunitRes, huRes_val, _, _⟩ :=
        reasm_unit_spec mem (back u') idx hwf' hidx hnotfree ss bs' hss hbs'_ref
      rw [hunitRes]
      congr 1
      apply Aeneas.Std.Slice.ext
      rw [huRes_val]
      unfold slotUnitBytes
      have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
      apply List.ext_getElem
      · dsimp only [back]
        rw [List.slice_length]
        show min (bs'.val.length - _) (_ - _) = u'.length
        have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
        rw [← hlenU_val, hu'len, hul']; omega
      · intro k hk1 hk2
        dsimp only [back] at hk1 ⊢
        have h1_le : slotBase r.data_max.val idx.val + 128 + lenU.val ≤ bs'.val.length := by omega
        have hk_lt : k < u'.val.length := hk2
        have hk_len : slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + k <
            slotBase r.data_max.val idx.val + 128 + lenU.val := by
          have : k < u'.length := hk_lt
          rw [hu'len, hul'] at this
          have hhd_le' : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := by rw [← hslv]; exact hhd_le
          omega
        have hget := List.getElem?_slice (slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val)
          (slotBase r.data_max.val idx.val + 128 + lenU.val) k bs'.val ⟨h1_le, hk_len⟩
        have hget_rhs : bs'.val[slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + k]? =
            (bs.val.setSlice! i1.val u'.val)[i1.val + k]? := by
          rw [hbs'_eq, Slice.setSlice!_val, ← hi1v']
        rw [hget_rhs] at hget
        have hmid : i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.val.length ∧ i1.val + k < bs.val.length := by
          show i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.length ∧ i1.val + k < bs.length
          rw [hi1v', hu'len, hul'] at *; omega
        rw [List.setSlice!_getElem?_middle bs.val u'.val i1.val _ hmid,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk_lt] at hget
        have hk1_eq : (List.slice (slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val)
            (slotBase r.data_max.val idx.val + 128 + (if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then
              (ss.val[idx.val]'hidx_vl).reach.val else (ss.val[idx.val]'hidx_vl).total.val)) bs'.val)[k]? =
            some (u'.val[k]'hk_lt) := by
          rw [← hlenU_val]; exact hget
        rw [List.getElem?_eq_getElem hk1] at hk1_eq
        exact Option.some.inj hk1_eq
    exact ⟨hwf', rfl, rfl, rfl, rfl, rfl, hunit_eq, bs', hbs'_ref, hbs'_len, hblk_same, hother_mem⟩

/-! ### `hold`, `held`, and `release` -/

/-- Holding slot `idx` when `r.holding = r.count` and every active slot `i ≠ idx`
matches `qrRest`. -/
private theorem reasm_hold_unheld_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hnotHold : r.holding = r.count) (hidx : idx.val < r.count.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hother : ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      (∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss.val[idx.val]'h).key = heldKey) ∧
      (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
        (ss.val[i]'hilen).phase.isActive = true →
          ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
      (∀ k q, (k, q) ∈ qrRest →
        ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
          (ss.val[i]'hilen).phase.isActive = true ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.hold mem r idx = ok r' ∧
      ReasmHeldInv mem cfg r' qrRest idx heldKey ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧
      reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx ∧
      ∀ ss0 ss1,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss0 →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
        ∀ (h1 : idx.val < ss0.val.length) (h2 : idx.val < ss1.val.length),
          (ss1.val[idx.val]'h2).key = (ss0.val[idx.val]'h1).key ∧
          (ss1.val[idx.val]'h2).cast = (ss0.val[idx.val]'h1).cast := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld, huniq⟩ := hwf.memSlices
  obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
  have hidx_sl : idx.val < ss.length := by omega
  have hidx_vl : idx.val < ss.val.length := by simpa [Slice.length] using hidx_sl
  obtain ⟨hidx_nf, hidx_key⟩ := hidx_info hidx_vl
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r.slots ss hss
  obtain ⟨sl, idxBackS, hidxMutS, hslv, hidxBackS⟩ := slice_index_mut_ok ss idx hidx_sl
  let heldSl : reasm.Slot := { sl with phase := .Held }
  let ss' := ss.set idx heldSl
  have hss'_val : ss'.val = ss.val.set idx.val heldSl := Slice.set_val_eq ss idx heldSl
  have hss'_len : ss'.length = ss.length := by simp only [Slice.length, hss'_val, List.length_set]
  have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
    hrefS ss' hss'_len
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { r with slots := backS ss', holding := idx }
  obtain ⟨e', hrec, he'v⟩ := reasm_recount_spec mem r0 ss' hss'_ref (by rw [hss'_len]; exact hcnt)
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { r0 with earliest := e' }
  have hhold_ok : reasm.Reassembly.hold mem r idx = ok r' := by
    unfold reasm.Reassembly.hold
    have hnotlt : ¬ (r.holding < r.count) := by show ¬ (r.holding.val < r.count.val); rw [hnotHold]; omega
    simp only [hnotlt, ↓reduceIte, bind_ok]
    rw [hmutS, bind_ok]
    show (Std.bind (Slice.index_mut_usize ss idx) _) = _
    rw [hidxMutS, bind_ok]
    show reasm.Reassembly.recount mem { r with slots := backS (idxBackS { sl with phase := .Held }), holding := idx } = ok r'
    rw [hidxBackS]
    exact hrec
  have hwf' : ReasmWf mem r' := by
    refine
      { laws := hwf.laws
        dataMaxBound := hwf.dataMaxBound
        dataMaxAligned := hwf.dataMaxAligned
        holdingBound := Nat.le_of_lt hidx
        memSlices := ⟨ss', bs, hss'_ref, hbs, by rw [hss'_len]; exact hcnt, hblen, ?_, ?_, ?_⟩ }
    · intro i hi
      dsimp only [r', r0] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq
        rw [List.getElem_set_self]
        have hwas := hswfs idx.val hidx
        exact
          { blocks01 := hwas.blocks01
            freeClean := fun h => nomatch h
            reachBound := by show sl.reach.val ≤ r.data_max.val; rw [hslv]; exact hwas.reachBound
            headBound := fun _ => by show sl.head.val ≤ 128; rw [hslv]; exact hwas.headBound hidx_nf
            zeroBound := fun _ => by show sl.zero.val ≤ sl.reach.val; rw [hslv]; exact hwas.zeroBound hidx_nf
            totalBound := fun _ => by
              show sl.total = reasm.UNKNOWN ∨ sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ r.data_max.val
              rw [hslv]; exact hwas.totalBound hidx_nf
            tailClean := fun _ => by show ∀ b, ceilDiv8 sl.reach.val ≤ b → _; rw [hslv]; exact hwas.tailClean hidx_nf
            keyCanon := fun _ => by show KeyCanonical sl.key; rw [hslv]; exact hwas.keyCanon hidx_nf }
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hswfs i hi
    · intro i hi
      dsimp only [r', r0] at hi
      have hil' : i < ss'.val.length := by show i < ss'.length; omega
      rw [show ss'.val[i]'hil' = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hil') by
        simp only [hss'_val]]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [List.getElem_set_ne (Ne.symm heq)]
        constructor
        · intro hh; have := (hheld i hi).mp hh; rw [hnotHold] at this; omega
        · intro hh; exact absurd hh heq
    · intro i j hi hj hne hacti hactj
      dsimp only [r', r0] at hi hj
      have hili : i < ss'.val.length := by show i < ss'.length; omega
      have hilj : j < ss'.val.length := by show j < ss'.length; omega
      have hget : ∀ k (hk : k < ss'.val.length),
          ss'.val[k]'hk = (ss.val.set idx.val heldSl)[k]'(by rw [← hss'_val]; exact hk) := by
        intro k hk; simp only [hss'_val]
      rw [hget i hili] at hacti ⊢
      rw [hget j hilj] at hactj ⊢
      by_cases hiidx : i = idx.val
      · subst hiidx; rw [List.getElem_set_self] at hacti; cases hacti
      · by_cases hjidx : j = idx.val
        · subst hjidx; rw [List.getElem_set_self] at hactj; cases hactj
        · rw [List.getElem_set_ne (Ne.symm hiidx)] at hacti ⊢
          rw [List.getElem_set_ne (Ne.symm hjidx)] at hactj ⊢
          exact huniq i j hi hj hne hacti hactj
  have hheld_eq_unit : reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx := by
    unfold reasm.Reassembly.held
    have hnotge : ¬ (r'.holding >= r'.count) := by
      show ¬ (idx.val ≥ r.count.val); omega
    simp only [hnotge, ↓reduceIte]
    unfold reasm.Reassembly.unit
    obtain ⟨sl0, hsl0, hsl0v⟩ := slice_index_ok ss idx hidx_sl
    obtain ⟨sl', hsl', hsl'v⟩ := slice_index_ok ss' idx (by rw [hss'_len]; exact hidx_sl)
    have hfields : sl'.head = sl0.head ∧ sl'.total = sl0.total ∧ sl'.reach = sl0.reach := by
      rw [hsl'v, hsl0v]
      have : ss'.val[idx.val]'(by show idx.val < ss'.length; omega) = heldSl := by
        simp only [hss'_val, List.getElem_set_self]
      rw [this]; simp only [heldSl, hslv, and_self]
    dsimp only [r', r0]
    simp only [hss'_ref, hss, hsl', hsl0, bind_ok]
    have hbase_eq : reasm.Reassembly.base mem { r0 with earliest := e' } idx =
        reasm.Reassembly.base mem r idx := rfl
    rw [hbase_eq, hfields.1, hfields.2.1, hfields.2.2]
  refine ⟨r', hhold_ok, ?_, rfl, rfl, hheld_eq_unit, ?_⟩
  · refine
      { wf := hwf'
        holdingEq := rfl
        heldLt := hidx
        notInQr := hnotIn
        pairwise := hpw
        matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
    rw [hss'_ref, Result.ok.injEq] at hss1; subst hss1
    rw [hbs, Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨he'v, ?_, ?_, ?_⟩
    · intro hh
      have : ss'.val[idx.val]'hh = heldSl := by simp only [hss'_val, List.getElem_set_self]
      rw [this]; show keyOf sl.key = heldKey; rw [hslv]; exact hidx_key
    · intro i hi hilen hact
      have hget : ss'.val[i]'hilen = (ss.val.set idx.val heldSl)[i]'(by rw [← hss'_val]; exact hilen) := by
        simp only [hss'_val]
      rw [hget] at hact ⊢
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self] at hact; cases hact
      · rw [List.getElem_set_ne (Ne.symm heq)] at hact ⊢
        exact hact_qr i hi (by simp only [Slice.length] at *; omega) heq hact
    · intro k q hmem
      obtain ⟨i, hicnt, hilen0, hine, hact, hm⟩ := hqr_act k q hmem
      have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
      refine ⟨i, hicnt, hilen', ?_, ?_⟩
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hact
      · simp only [hss'_val, List.getElem_set_ne (Ne.symm hine)]; exact hm
  · intro ss0 ss1 h0 h1 hl1 hl2
    rw [hss, Result.ok.injEq] at h0; subst h0
    rw [hss'_ref, Result.ok.injEq] at h1; subst h1
    have : ss'.val[idx.val]'hl2 = heldSl := by simp only [hss'_val, List.getElem_set_self]
    rw [this]; simp only [heldSl, hslv, and_self]

/-- Holding slot `idx ≠ r.holding` when every active slot `i ≠ idx` matches `qrRest`
(works whether or not another slot was previously held, and right after `unit_mut`). -/
theorem reasm_hold_other_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hhold_ne : r.holding.val ≠ idx.val)
    (hnotIn : ∀ q, (heldKey, q) ∉ qrRest) (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hother : ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      (∀ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss.val[idx.val]'h).key = heldKey) ∧
      (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
        (ss.val[i]'hilen).phase.isActive = true →
          ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
            SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
      (∀ k q, (k, q) ∈ qrRest →
        ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
          (ss.val[i]'hilen).phase.isActive = true ∧
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.hold mem r idx = ok r' ∧
      ReasmHeldInv mem cfg r' qrRest idx heldKey ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧
      reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx ∧
      ∀ ss0 ss1,
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss0 →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
        ∀ (h1 : idx.val < ss0.val.length) (h2 : idx.val < ss1.val.length),
          (ss1.val[idx.val]'h2).key = (ss0.val[idx.val]'h1).key ∧
          (ss1.val[idx.val]'h2).cast = (ss0.val[idx.val]'h1).cast := by
  by_cases hlt : r.holding < r.count
  · have hltv : r.holding.val < r.count.val := by scalar_tac
    obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld_iff, huniq⟩ := hwf.memSlices
    obtain ⟨hidx_info, hact_qr, hqr_act⟩ := hother ss bs hss hbs
    let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with holding := r.count }
    have hwf_slices : ∃ (ss0 : Slice reasm.Slot) (bs0 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0 ∧
        ∃ (hcnt0 : r0.count.val ≤ ss0.length),
          r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length ∧
          (∀ (i : Nat) (hi : i < r0.count.val),
            SlotWf r0.data_max.val bs0 i (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega))) ∧
          (∀ (i : Nat) (hi : i < r0.count.val), i ≠ r.holding.val →
            ((ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).phase = .Held ↔ i = r0.holding.val)) ∧
          (∀ (i j : Nat) (hi : i < r0.count.val) (hj : j < r0.count.val),
            i ≠ j →
            (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).phase.isActive = true →
            (ss0.val[j]'(by simp only [Slice.length] at hcnt0; omega)).phase.isActive = true →
            (ss0.val[i]'(by simp only [Slice.length] at hcnt0; omega)).key ≠
              (ss0.val[j]'(by simp only [Slice.length] at hcnt0; omega)).key) :=
      ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs,
        fun i hi hne => ⟨fun hh => absurd ((hheld_iff i hi).mp hh) hne, fun heq => by dsimp only [r0] at hi heq; omega⟩,
        huniq⟩
    obtain ⟨r1, hfree, hwf1, hcnt1, hdm1, hhold1, hrel1⟩ :=
      reasm_free_wf_spec mem r0 r.holding hwf.laws hwf.dataMaxBound hwf.dataMaxAligned
        (le_refl _) hltv (by dsimp only [r0]; omega) hwf_slices
    have hrel_ok : reasm.Reassembly.release mem r = ok r1 := by
      unfold reasm.Reassembly.release
      have hnotge : ¬ (r.holding >= r.count) := by show ¬ (r.holding.val ≥ r.count.val); omega
      simp only [hnotge, ↓reduceIte]; exact hfree
    obtain ⟨ss1, bs1, hss1, hbs1, hcnt1_le, hblen1, _⟩ := hwf1.memSlices
    obtain ⟨_, hss1_len, hbs1_len, hss1_set, hother_mem1⟩ := hrel1 ss bs ss1 bs1 hss hbs hss1 hbs1
    have hhold_vl : r.holding.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
    have hss1_val := hss1_set hhold_vl
    have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
    have hidx_vl1 : idx.val < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
    have hidx_sl_eq : ss1.val[idx.val]'hidx_vl1 = ss.val[idx.val]'hidx_vl := by
      simp only [hss1_val, List.getElem_set_ne hhold_ne]
    have hhold1_eq : r1.holding = r1.count := by rw [hhold1, hcnt1]
    have hother1 : ∀ ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bs' →
        (∀ (h : idx.val < ss'.val.length),
          (ss'.val[idx.val]'h).phase ≠ .Free ∧ keyOf (ss'.val[idx.val]'h).key = heldKey) ∧
        (∀ (i : Nat), i < r1.count.val → ∀ (hilen : i < ss'.val.length), i ≠ idx.val →
          (ss'.val[i]'hilen).phase.isActive = true →
            ∃ q, (keyOf (ss'.val[i]'hilen).key, q) ∈ qrRest ∧
              SlotMatches cfg r1.data_max.val bs' i (ss'.val[i]'hilen) (keyOf (ss'.val[i]'hilen).key) q) ∧
        (∀ k q, (k, q) ∈ qrRest →
          ∃ (i : Nat), i < r1.count.val ∧ ∃ (hilen : i < ss'.val.length), i ≠ idx.val ∧
            (ss'.val[i]'hilen).phase.isActive = true ∧
            SlotMatches cfg r1.data_max.val bs' i (ss'.val[i]'hilen) k q) := by
      intro ss' bs' hss' hbs'
      rw [hss1, Result.ok.injEq] at hss'; subst hss'
      rw [hbs1, Result.ok.injEq] at hbs'; subst hbs'
      refine ⟨fun h => by rw [hidx_sl_eq]; exact hidx_info hidx_vl, ?_, ?_⟩
      · intro i hi hilen hne hact
        have hi0 : i < r.count.val := by rw [← hcnt1]; exact hi
        have hilen0 : i < ss.val.length := by simp only [Slice.length] at hss1_len; omega
        have hget : ss1.val[i]'hilen = (ss.val.set r.holding.val { ss.val[r.holding.val]'hhold_vl with phase := .Free })[i]'(by
            rw [← hss1_val]; exact hilen) := by simp only [hss1_val]
        rw [hget] at hact ⊢
        by_cases hih : i = r.holding.val
        · subst hih; rw [List.getElem_set_self] at hact; cases hact
        · rw [List.getElem_set_ne (Ne.symm hih)] at hact ⊢
          obtain ⟨q, hmem, hm⟩ := hact_qr i hi0 hilen0 hne hact
          have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen
            exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen
          exact ⟨q, hmem, by rw [hdm1]; exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm⟩
      · intro k q hmem
        obtain ⟨i, hicnt, hilen0, hine, hact, hm⟩ := hqr_act k q hmem
        have hih : i ≠ r.holding.val := by
          intro heq; subst heq
          have hh : (ss.val[r.holding.val]'hilen0).phase = .Held := (hheld_iff r.holding.val hltv).mpr rfl
          rw [hh] at hact; cases hact
        have hilen1 : i < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
        have hblen_i : slotBase r.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen
          exact Nat.le_trans (Nat.mul_le_mul_right _ hicnt) hblen
        refine ⟨i, by rw [hcnt1]; exact hicnt, hilen1, hine, ?_, ?_⟩
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih)]; exact hact
        · simp only [hss1_val, List.getElem_set_ne (Ne.symm hih), hdm1]
          exact slotMatches_of_mem_eq hwf.dataMaxAligned hblen_i hbs1_len (hother_mem1 i hih) hm
    obtain ⟨r', hhold1_run, hheldInv', hcnt', hdm', hheld_u1, hkc'⟩ :=
      reasm_hold_unheld_spec mem cfg r1 qrRest idx heldKey hwf1 hhold1_eq (by rw [hcnt1]; exact hidx)
        hnotIn hpw hother1
    have hhold_full : reasm.Reassembly.hold mem r idx = ok r' := by
      unfold reasm.Reassembly.hold at hhold1_run ⊢
      have hnotlt1 : ¬ (r1.holding < r1.count) := by show ¬ (r1.holding.val < r1.count.val); rw [hhold1_eq]; omega
      simp only [hlt, ↓reduceIte, hrel_ok, bind_ok]
      simp only [hnotlt1, ↓reduceIte, bind_ok] at hhold1_run
      exact hhold1_run
    have hunit_eq : reasm.Reassembly.unit mem r1 idx = reasm.Reassembly.unit mem r idx := by
      have hnf : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss' →
          ∀ (h : idx.val < ss'.val.length), (ss'.val[idx.val]'h).phase ≠ .Free := fun ss' h' h => by
        rw [hss, Result.ok.injEq] at h'; subst h'; exact (hidx_info h).1
      have hnf1 : ∀ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss' →
          ∀ (h : idx.val < ss'.val.length), (ss'.val[idx.val]'h).phase ≠ .Free := fun ss' h' h => by
        rw [hss1, Result.ok.injEq] at h'; subst h'; rw [hidx_sl_eq]; exact (hidx_info hidx_vl).1
      obtain ⟨_, u, hu, hulen, huv⟩ := reasm_unit_spec mem r idx hwf hidx hnf ss bs hss hbs
      obtain ⟨_, u1, hu1, hu1len, hu1v⟩ := reasm_unit_spec mem r1 idx hwf1 (by rw [hcnt1]; exact hidx) hnf1 ss1 bs1 hss1 hbs1
      rw [hu, hu1]; congr 1
      rw [Slice.eq_iff]
      apply List.ext_getElem?
      intro j
      have hdm1_eq : r1.data_max.val = r.data_max.val := congrArg UScalar.val hdm1
      rw [hu1len, hulen, hidx_sl_eq, hdm1_eq]
      set tlen := if (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN then (ss.val[idx.val]'hidx_vl).reach.val
          else (ss.val[idx.val]'hidx_vl).total.val
      unfold slotUnitBytes
      simp only [List.slice, List.getElem?_take, List.getElem?_drop]
      split_ifs with hj
      · have hslot_wf := hswfs idx.val hidx
        have hhd_le : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := hslot_wf.headBound (hidx_info hidx_vl).1
        have htot_le : tlen ≤ r.data_max.val := by
          dsimp only [tlen]
          by_cases htu : (ss.val[idx.val]'hidx_vl).total = reasm.UNKNOWN
          · simp only [htu, ↓reduceIte]; exact hslot_wf.reachBound
          · simp only [htu, ↓reduceIte]
            rcases hslot_wf.totalBound (hidx_info hidx_vl).1 with h1 | h2
            · exact absurd h1 htu
            · exact h2.2
        have hbase_le : slotBase r.data_max.val idx.val ≤ slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + j := by omega
        have hbase_lt : slotBase r.data_max.val idx.val + 128 - (ss.val[idx.val]'hidx_vl).head.val + j < slotBase r.data_max.val (idx.val + 1) := by
          have hsucc : slotBase r.data_max.val (idx.val + 1) = slotBase r.data_max.val idx.val + slotBytesNat r.data_max.val := by
            unfold slotBase; rw [Nat.succ_mul]
          unfold slotBytesNat at hsucc; omega
        exact hother_mem1 idx.val (Ne.symm hhold_ne) _ hbase_le hbase_lt
      · rfl
    exact ⟨r', hhold_full, hheldInv', by rw [hcnt', hcnt1], by rw [hdm', hdm1], hheld_u1.trans hunit_eq,
      fun ss0 ss2 h0 h2 hl1 hl2 => by
        rw [hss, Result.ok.injEq] at h0; subst h0
        have := hkc' ss1 ss2 hss1 h2 hidx_vl1 hl2
        rw [hidx_sl_eq] at this; exact this⟩
  · have hnotHold : r.holding = r.count := UScalar.eq_of_val_eq (by
      have hge : r.count.val ≤ r.holding.val := by
        have : ¬ (r.holding.val < r.count.val) := hlt; omega
      have hle := hwf.holdingBound; omega)
    exact reasm_hold_unheld_spec mem cfg r qrRest idx heldKey hwf hnotHold hidx hnotIn hpw hother

/-- `reasm.Reassembly.hold` directly under `ReasmInv`. -/
theorem reasm_hold_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let k := keyOf (ss.val[idx.val]'h).key
        reasm.Reassembly.hold mem r idx = ok r' ∧
        ReasmHeldInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k))) idx k ∧
        r'.count = r.count ∧ r'.data_max = r.data_max ∧
        reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hcnt, _, hswfs, hheld_iff, huniq⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := by simp only [Slice.length] at hcnt; omega
  have hidx_act := hact ss hss hidx_vl
  have hidx_nf : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by
    intro hf; rw [hf] at hidx_act; cases hidx_act
  have hhold_ne : r.holding.val ≠ idx.val := by
    intro heq
    have hh : (ss.val[idx.val]'hidx_vl).phase = .Held := (hheld_iff idx.val hidx).mpr heq.symm
    rw [hh] at hidx_act; cases hidx_act
  have hidx_canon : KeyCanonical (ss.val[idx.val]'hidx_vl).key := (hswfs idx.val hidx).keyCanon hidx_nf
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨r', hhold, hheldInv, hcnt', hdm', hunit, _⟩ :=
    reasm_hold_other_spec mem cfg r (qr.filter (fun e => decide (e.1 ≠ k))) idx k
      hinv.wf hidx hhold_ne (fun q hm => by rw [List.mem_filter] at hm; simp at hm)
      (pairwise_filter hinv.pairwise k)
      (fun ss1 bs1 h1 hb1 => by
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hbs, Result.ok.injEq] at hb1; subst hb1
        refine ⟨fun _ => ⟨hidx_nf, rfl⟩, ?_, ?_⟩
        · intro i hi hilen hne hacti
          obtain ⟨qi, hmemi, hmi⟩ := hact_qr i hi hilen hacti
          refine ⟨qi, List.mem_filter.mpr ⟨hmemi, decide_eq_true ?_⟩, hmi⟩
          intro hkeq
          exact huniq i idx.val hi hidx hne hacti hidx_act (keyOf_inj hmi.keyCanon hidx_canon hkeq)
        · intro k' q' hmem'
          rw [List.mem_filter] at hmem'
          obtain ⟨hmem_qr, hkne⟩ := hmem'
          simp only [decide_eq_true_eq] at hkne
          obtain ⟨i, hicnt, hilen, hacti, hmi⟩ := hqr_act k' q' hmem_qr
          have hine : i ≠ idx.val := by intro heq; subst heq; exact hkne hmi.keyEq
          exact ⟨i, hicnt, hilen, hine, hacti, hmi⟩)
  exact ⟨hidx_vl, r', hhold, hheldInv, hcnt', hdm', hunit⟩

theorem reasm_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    reasm.Reassembly.held mem r = reasm.Reassembly.unit mem r heldAt := by
  unfold reasm.Reassembly.held
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]

theorem reasm_held_empty_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.held mem r = ok (Array.to_slice (Std.Array.empty U8)) := by
  unfold reasm.Reassembly.held
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

/-- `reasm.Reassembly.release` under `ReasmHeldInv`: frees the held slot,
recounts `earliest`, and restores `ReasmInv mem cfg r' qr` with `r'.holding = r'.count`. -/
theorem reasm_release_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    ∃ r', reasm.Reassembly.release mem r = ok r' ∧
      ReasmInv mem cfg r' qr ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r'.count := by
  obtain ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs, hheld_iff, huniq⟩ := hheld.wf.memSlices
  obtain ⟨_, _, hact_qr, hqr_act⟩ := hheld.matchSlices ss bs hss hbs
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with holding := r.count }
  have hfree := reasm_free_other_spec mem cfg r0 qr heldAt hheld.wf.laws hheld.wf.dataMaxBound
    hheld.wf.dataMaxAligned (le_refl _) hheld.heldLt (by dsimp only [r0]; have := hheld.heldLt; omega) hheld.pairwise
    ⟨ss, bs, hss, hbs, hcnt, hblen, hswfs,
      fun i hi hne => ⟨fun hh => absurd ((hheld_iff i hi).mp hh) (by rw [hheld.holdingEq]; exact hne),
        fun heq => by dsimp only [r0] at hi heq; omega⟩,
      huniq,
      fun i hi hilen _ hact => hact_qr i hi hilen hact,
      fun k q hmem => by
        obtain ⟨i, hicnt, hilen, hact, hm⟩ := hqr_act k q hmem
        have hine : i ≠ heldAt.val := by
          intro heq; subst heq
          have hh : (ss.val[heldAt.val]'hilen).phase = .Held :=
            (hheld_iff heldAt.val hheld.heldLt).mpr (congrArg UScalar.val hheld.holdingEq.symm)
          rw [hh] at hact; cases hact
        exact ⟨i, hicnt, hilen, hine, hact, hm⟩⟩
  obtain ⟨r', hok, hinv', hcnt', hdm', hhold'⟩ := hfree
  refine ⟨r', ?_, hinv', hcnt', hdm', by rw [hhold', hcnt']⟩
  unfold reasm.Reassembly.release
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]
  exact hok

/-- `reasm.Reassembly.release` is a no-op when nothing is held (`r.holding = r.count`). -/
theorem reasm_release_noop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.release mem r = ok r := by
  unfold reasm.Reassembly.release
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

/-! ### Recoverability: draining `Whole.State.reasm` via `expireReasm4`/`expireReasm6` -/

/-- Condition under which an IPv4 reassembly entry may expire silently (`owe = []`)
in `Whole.Step.expireReasm4`: no offset-zero fragment, abandoned, ICMPv4 error
suppressed by RFC 1122 section 3.2.2, directed broadcast, or no route back to source. -/
def V4SilentExpire (cfg : HostConfig) (paths : HostPaths)
    (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  r.zero = none ∨ r.abandoned = true ∨
  ∃ z, r.zero = some z ∧
    (FictionetSpec.Ip.Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ ∨
     (hostAddresses cfg).directedBroadcast (addr4 (destination4 z.header)) ∨
     (∀ out x, FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
          broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout out x →
        ¬ ∃ hop, FirstHop cfg paths (Whole.key4Datagram out) hop))

/-- Condition under which an IPv4 reassembly entry can expire in `Whole.Step.expireReasm4`,
either silently (`owe = []`) or emitting frames `owe ≠ []` all satisfying `P`. -/
def V4ExpirableWith (cfg : HostConfig) (paths : HostPaths)
    (P : StackBoundary.Frame → Prop) (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  V4SilentExpire cfg paths r ∨
  ∃ owe z out x,
    owe ≠ [] ∧ (∀ f ∈ owe, P f) ∧
    r.zero = some z ∧ r.abandoned = false ∧
    Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram out))) out owe ∧
    FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x

private theorem max_deadline_ge (cfg : HostConfig)
    (entries : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (t : Nat) :
    let t' := entries.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t
    t ≤ t' ∧ ∀ e ∈ entries, e.2.first + timeout cfg e.1 ≤ t' := by
  induction entries generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max t (a.2.first + timeout cfg a.1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro e he
    rcases he with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e hmem

/-- Some entry of a nonempty table has the earliest deadline. -/
private theorem exists_min_deadline (cfg : HostConfig)
    (l : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, x.2.first + timeout cfg x.1 ≤ y.2.first + timeout cfg y.1 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    by_cases hr : rest = []
    · subst hr
      exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := ih hr
      by_cases hle : a.2.first + timeout cfg a.1 ≤ x.2.first + timeout cfg x.1
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin y hy)
      · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hmin y hy

/-- Expire the reassemblies one by one, the earliest deadline first, each at its own deadline (so no
other one is past its deadline at that moment): `OnTimeLog` stays, every event is timed between the
earliest deadline `t0` and the latest `T`, and nothing crosses the layer's edges. -/
private theorem drain_reasm_aux (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (t0 T : Nat) :
    ∀ (n : Nat) (l : List Whole.Ev) (q : Whole.State),
      q.reasm.length ≤ n →
      q.held = none →
      IpLayerRuns.Runs cfg ch l q →
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      (∀ e ∈ q.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T) →
      (∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) →
      ∃ (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
        IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
        Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
        (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
          (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
          ∃ te, (Whole.whole cfg ch).time e = some te ∧ t0 ≤ te ∧ te ≤ T) ∧
        (∀ f ∈ added, P f) ∧
        q'.reasm = [] ∧
        q'.owed = q.owed ++ added ∧
        q'.paths = q.paths ∧
        q'.errors6 = q.errors6 ∧
        q'.sent4 = q.sent4 ∧
        q'.sent6 = q.sent6 ∧
        q'.sent6Frag = q.sent6Frag ∧
        q'.held = none := by
  intro n
  induction n with
  | zero =>
    intro l q hlen hheld hrun hlog _ _ _
    have hnil : q.reasm = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
      (fun _ h => nomatch h), (fun _ h => nomatch h), hnil, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
  | succ n ih =>
    intro l q hlen hheld hrun hlog hunf hdl hv4
    by_cases hne : q.reasm = []
    · exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
        (fun _ h => nomatch h), (fun _ h => nomatch h), hne, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
    obtain ⟨⟨k, r⟩, hmem, hmin⟩ := exists_min_deadline cfg q.reasm hne
    have hunf_r : ¬ ∃ n z, Finished r n z := hunf (k, r) hmem
    obtain ⟨hdl_lo, hdl_hi⟩ := hdl (k, r) hmem
    have hfilt_len : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length ≤ n := by
      have hlt : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length < q.reasm.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(k, r), hmem, by simp⟩
      omega
    have hstep_ex : ∃ (ev : Whole.Ev) (owe : List StackBoundary.Frame) (q1 : Whole.State),
        Whole.Step cfg ch q ev q1 ∧
        (Whole.whole cfg ch).below ev = [] ∧ (Whole.whole cfg ch).above ev = [] ∧
        (Whole.whole cfg ch).up ev = [] ∧ (Whole.whole cfg ch).down ev = [] ∧
        (Whole.whole cfg ch).time ev = some (r.first + timeout cfg k) ∧
        (∀ f ∈ owe, P f) ∧
        q1 = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } := by
      cases hk : k with
      | v4 s d p i =>
        subst hk
        rcases hv4 (.v4 s d p i) r hmem ⟨s, d, p, i, rfl⟩ with hsil | ⟨owe, z, out, x, hne', hP, hz, hab, hcar, herr⟩
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) [], [], _, ?_,
            rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r, Or.inl ⟨rfl, ?_⟩, ?_⟩
          · rcases hsil with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · cases q; simp_all
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) owe, owe, _, ?_,
            rfl, rfl, rfl, rfl, rfl, hP, rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r,
            Or.inr ⟨hne', z, out, x, hz, hab, hcar, herr⟩, ?_⟩
          cases q; simp_all
      | v6 s d i =>
        subst hk
        refine ⟨.expireReasm6 (r.first + timeout cfg (.v6 s d i)) (.v6 s d i) none, [], _, ?_,
          rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
        refine ⟨r, hmem, ⟨s, d, i, rfl⟩, Nat.le_refl _, hunf_r, trivial, ?_⟩
        cases q; simp_all [Whole.State.owe]
    obtain ⟨ev, owe, q1, hstep, hbel, habv, hup, hdn, htm, hPowe, hq1⟩ := hstep_ex
    have hrun1 : IpLayerRuns.Runs cfg ch (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    have hlog1 : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ [ev]) := by
      refine IpLayerRuns.onTimeLog_snoc hlog hrun ?_
      rintro t ht ⟨k', r', hm', _, hlt⟩
      rw [htm, Option.some.injEq] at ht
      have := hmin (k', r') hm'
      simp only at this
      omega
    have hunf1 : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z := by
      intro e he; rw [hq1] at he
      exact hunf e (List.mem_of_mem_filter he)
    have hdl1 : ∀ e ∈ q1.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T := by
      intro e he; rw [hq1] at he
      exact hdl e (List.mem_of_mem_filter he)
    have hv4_1 : ∀ k' r', (k', r') ∈ q1.reasm → (∃ s d p i, k' = .v4 s d p i) →
        V4ExpirableWith cfg q1.paths P r' := by
      intro k' r' hmem' hk'
      rw [hq1] at hmem' ⊢
      exact hv4 k' r' (List.mem_of_mem_filter hmem') hk'
    obtain ⟨ext, added, q', hrun', hlog', hio', hPadd, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
      hheld'⟩ :=
      ih (l ++ [ev]) q1 (by rw [hq1]; exact hfilt_len) (by rw [hq1]; exact hheld) hrun1 hlog1 hunf1 hdl1 hv4_1
    refine ⟨ev :: ext, owe ++ added, q', ?_, ?_, ?_, ?_, hreasm', ?_,
      by rw [hpaths', hq1], by rw [herr6', hq1], by rw [hs4', hq1],
      by rw [hs6', hq1], by rw [hs6f', hq1], hheld'⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun'
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlog'
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem'
      · exact ⟨hbel, habv, hup, hdn, _, htm, hdl_lo, hdl_hi⟩
      · exact hio' e hmem'
    · intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact hPowe f h1
      · exact hPadd f h2
    · rw [howed', hq1, List.append_assoc]

/-- General reassembly drain: a run's state `q` with `q.held = none`, every slot unfinished and not past
its deadline at `t` (`t ≤ first + timeout`), and IPv4 slots expirable with `P`-frames: expiring the
slots in order of deadline, each at its own deadline, empties `q.reasm`, keeps the log on time, and
appends only `P`-satisfying frames to `q.owed`. Every event is timed at some `te` with `t ≤ te ≤ T`. -/
theorem reasm_drain_recoverable_with_owe (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (l : List Whole.Ev) (q : Whole.State) (t : Nat)
    (hheld : q.held = none)
    (hrun : IpLayerRuns.Runs cfg ch l q)
    (hlog : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hdl : ∀ e ∈ q.reasm, t ≤ e.2.first + timeout cfg e.1)
    (hv4 : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) :
    ∃ (T : Nat) (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
      t ≤ T ∧
      IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
      (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
        (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
        ∃ te, (Whole.whole cfg ch).time e = some te ∧ t ≤ te ∧ te ≤ T) ∧
      (∀ f ∈ added, P f) ∧
      q'.reasm = [] ∧
      q'.owed = q.owed ++ added ∧
      q'.paths = q.paths ∧
      q'.errors6 = q.errors6 ∧
      q'.sent4 = q.sent4 ∧
      q'.sent6 = q.sent6 ∧
      q'.sent6Frag = q.sent6Frag ∧
      q'.held = none := by
  obtain ⟨ht_le, hbound⟩ := max_deadline_ge cfg q.reasm t
  obtain ⟨ext, added, q', hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f', hheld'⟩ :=
    drain_reasm_aux cfg ch P t (q.reasm.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t)
      q.reasm.length l q (Nat.le_refl _) hheld hrun hlog hunf
      (fun e he => ⟨hdl e he, hbound e he⟩) hv4
  exact ⟨_, ext, added, q', ht_le, hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
    hheld'⟩

end Engine

end IpLayerReassemble
