module

public import QpackProofs.Effect.String
import all FictionetProtoQpack.Groups.decoder_read_feedback
import all FictionetProtoQpack.Groups.decoder_read_indexed
import all FictionetProtoQpack.Groups.decoder_read_insert_literal
import all FictionetProtoQpack.Groups.decoder_read_insert_name_ref
import all FictionetProtoQpack.Groups.decoder_read_instruction
import all FictionetProtoQpack.Groups.decoder_read_literal
import all FictionetProtoQpack.Groups.decoder_read_name_reference
import all FictionetProtoQpack.Groups.decoder_read_post_base_indexed
import all FictionetProtoQpack.Groups.decoder_read_post_base_name_reference
import all FictionetProtoQpack.Groups.decoder_read_representation

@[expose] public section

set_option autoImplicit false

/-! # The readers

What the translated readers' results mean in the spec (`refOf`, `RepHolds`,
`insRefOf`, `InstrHolds`, `feedbackOf`), and the three readers against the
spec's parsers: `read_representation_spec` (`Qpack.parseRep`),
`read_instruction_spec` (`Qpack.parseEncoderInstr`) and `read_feedback_spec`
(`Qpack.parseDecoderInstr`).

Each reader branches on the first octet's high bits: the flag worth `2^k`
set is the spec's `(x / 2^k) % 2 == 1` (`and_bit`), and given the earlier
tests failed it is the spec's `x ≥ ...` test. One lemma per translated
function (`read_indexed_spec`, ...) proves its branch, given the octet's
range. -/

open Aeneas Aeneas.Std Result
open Library PrefixIntRefines
open fictionet_proto_qpack

namespace QpackRefines

def refOf : decoder.Reference → Qpack.FieldRef
  | .Static i => .static i.val
  | .Relative i => .relative i.val
  | .PostBase i => .postBase i.val

/-- Named holding witness for a pair of literal strings. -/
structure LiteralPairHolds (block : List U8) (nm val : decoder.Text) {α : Type}
    (mk : Qpack.Bytes → Qpack.Bytes → α) (target : α) where
  nameBytes : Qpack.Bytes
  value : Qpack.Bytes
  nameHolds : TextHolds block nm nameBytes
  valueHolds : TextHolds block val value
  specEq : target = mk nameBytes value

/-- A representation read from the block, and the representation the spec reads. -/
def RepHolds (block : List U8) : decoder.Representation → Qpack.Rep → Prop
  | .Indexed r, rep => rep = .indexed (refOf r)
  | .NameReference never «name» value, rep => ∃ v, TextHolds block value v ∧
      rep = .literalRef never (refOf «name») v
  | .Literal never «name» value, rep => Nonempty (LiteralPairHolds block «name» value (.literal never) rep)

def insRefOf : decoder.Name → Qpack.InsRef
  | .Static i => .static i.val
  | .Dynamic i => .dynamic i.val

def InstrHolds (block : List U8) : decoder.Instruction → Qpack.EncoderInstr → Prop
  | .SetCapacity c, i => i = .setCapacity c.val
  | .InsertNameRef «name» value, i => ∃ v, TextHolds block value v ∧ i = .insertNameRef (insRefOf «name») v
  | .InsertLiteral «name» value, i => Nonempty (LiteralPairHolds block «name» value .insertLiteral i)
  | .Duplicate r, i => i = .duplicate r.val

def feedbackOf : decoder.Feedback → Qpack.DecoderInstr
  | .SectionAck s => .sectionAck s.val
  | .StreamCancel s => .streamCancel s.val
  | .Increment k => .insertCountIncrement k.val

/-- Named outcome when `read_representation` succeeds. -/
structure RepOk (L : decoder.Limits) (block : Slice U8) (here : Usize)
    (rep : decoder.Representation) (next : Usize) where
  spec : Qpack.Rep
  parses : Qpack.parseRep (limitsOf L) (octs (block.val.drop here.val)) =
    .ok (spec, octs (block.val.drop next.val))
  holds : RepHolds block.val rep spec
  lt : here.val < next.val
  le : next.val ≤ block.val.length

/-- Named outcome when `read_instruction` succeeds. -/
structure InstrOk (L : decoder.Limits) (block : Slice U8) (here : Usize)
    (instr : decoder.Instruction) (next : Usize) where
  spec : Qpack.EncoderInstr
  parses : Qpack.parseEncoderInstr (limitsOf L) (octs (block.val.drop here.val)) =
    .ok (spec, octs (block.val.drop next.val))
  holds : InstrHolds block.val instr spec
  lt : here.val < next.val
  le : next.val ≤ block.val.length

/-- What `read_representation_spec` says of a result. -/
def RepResult (L : decoder.Limits) (block : Slice U8) (here : Usize) :
    core.result.Result (decoder.Representation × Usize) decoder.Fail → Prop
  | .Ok (rep, next) => Nonempty (RepOk L block here rep next)
  | .Err f => Qpack.parseRep (limitsOf L) (octs (block.val.drop here.val)) = .error (failOf f)

/-- What `read_instruction_spec` says of a result. -/
def InstrResult (L : decoder.Limits) (block : Slice U8) (here : Usize) :
    core.result.Result (decoder.Instruction × Usize) decoder.Fail → Prop
  | .Ok (i, next) => Nonempty (InstrOk L block here i next)
  | .Err f => Qpack.parseEncoderInstr (limitsOf L) (octs (block.val.drop here.val)) = .error (failOf f)

theorem bit128 (x : U8) : (x &&& 128#u8 != 0#u8) = (x.val / 128 % 2 == 1) := and_bit x _ 7 rfl
theorem bit64 (x : U8) : (x &&& 64#u8 != 0#u8) = (x.val / 64 % 2 == 1) := and_bit x _ 6 rfl
theorem bit32 (x : U8) : (x &&& 32#u8 != 0#u8) = (x.val / 32 % 2 == 1) := and_bit x _ 5 rfl
theorem bit16 (x : U8) : (x &&& 16#u8 != 0#u8) = (x.val / 16 % 2 == 1) := and_bit x _ 4 rfl
theorem bit8 (x : U8) : (x &&& 8#u8 != 0#u8) = (x.val / 8 % 2 == 1) := and_bit x _ 3 rfl

theorem u8_lt (x : U8) : x.val < 256 := by have := x.hmax; simp at this; omega

/-! ## Field line representations -/

/-- Section 4.5.2, `1 T` and an index. -/
theorem read_indexed_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h : x.val ≥ 0x80) :
    ∃ r, decoder.read_indexed block here x L = ok r ∧ RepResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .fieldIndex block here 6#u8 ⟨6, by decide, by decide⟩
    rfl (Nat.le_of_lt hat)
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_indexed
  simp only [hr, bind_ok, lift, bit64]
  cases r with
  | Err f =>
    refine ⟨_, rfl, ?_⟩
    simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h, ↓reduceIte]
    simp only at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, h1, h2⟩ := hspec
    simp only at hs
    cases hc : (x.val / 64 % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
      refine ⟨_, rfl, ?_⟩
      exact ⟨{
        spec := Qpack.Rep.indexed (.relative v.val)
        parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h, ↓reduceIte, hs, hc, Bool.false_eq_true]
        holds := rfl, lt := h1, le := h2
      }⟩
    · simp only [↓reduceIte, uncurry_apply_pair]
      refine ⟨_, rfl, ?_⟩
      exact ⟨{
        spec := Qpack.Rep.indexed (.static v.val)
        parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h, ↓reduceIte, hs, hc]
        holds := rfl, lt := h1, le := h2
      }⟩

/-- Section 4.5.4, `01 N T`, a name index, then the value. -/
theorem read_name_reference_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h1 : ¬ x.val ≥ 0x80) (h2 : x.val ≥ 0x40) :
    ∃ r, decoder.read_name_reference block here x L = ok r ∧ RepResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .fieldIndex block here 4#u8 ⟨4, by decide, by decide⟩
    rfl (Nat.le_of_lt hat)
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_name_reference
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    refine ⟨_, rfl, ?_⟩
    simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, ↓reduceIte]
    simp only at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, hlt, hle⟩ := hspec
    simp only at hs
    obtain ⟨r1, hr1, hspec1⟩ := read_str8_spec L hL block hb next hle
    simp only [uncurry_apply_pair, hr1, bind_ok]
    cases r1 with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, ↓reduceIte, hs, hspec1]
    | Ok value =>
      obtain ⟨t, n2⟩ := value
      obtain ⟨st⟩ := hspec1
      have hs1 := st.reads8
      have hne := st.nextEq
      subst hne
      have hlt1 := st.lt
      have ht := st.holds
      simp only [lift, bind_ok, bit16, bit32, uncurry_apply_pair]
      have hend := ht.2.1
      cases hc : (x.val / 16 % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        refine ⟨_, rfl, ⟨{
          spec := Qpack.Rep.literalRef (x.val / 32 % 2 == 1) (.relative v.val) st.str
          parses := by
            simp only [hcons, Qpack.parseRep, oct_toNat, h1, h2, ↓reduceIte, hs, hs1, hc,
              Bool.false_eq_true]
          holds := ⟨st.str, ht, rfl⟩
          lt := by omega
          le := hend
        }⟩⟩
      · simp only [↓reduceIte, bind_ok]
        refine ⟨_, rfl, ⟨{
          spec := Qpack.Rep.literalRef (x.val / 32 % 2 == 1) (.static v.val) st.str
          parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h1, h2, ↓reduceIte, hs, hs1, hc]
          holds := ⟨st.str, ht, rfl⟩
          lt := by omega
          le := hend
        }⟩⟩

/-- Section 4.5.6, `001 N`, the name, then the value. -/
theorem read_literal_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h1 : ¬ x.val ≥ 0x80) (h2 : ¬ x.val ≥ 0x40) (h3 : x.val ≥ 0x20) :
    ∃ r, decoder.read_literal block here x L = ok r ∧ RepResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_str_spec L hL block hb here 4#u8 4 (by simp) rfl
    (Nat.le_of_lt hat)
  unfold decoder.read_literal
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    rw [hcons] at hspec
    refine ⟨_, rfl, ?_⟩
    simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, ↓reduceIte]
    simp only [readStrAt] at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨t, n1⟩ := found
    obtain ⟨sn_ok⟩ := hspec
    have hsn := sn_ok.reads
    have hne1 := sn_ok.nextEq
    subst hne1
    have hlt := sn_ok.lt
    have htn := sn_ok.holds
    rw [hcons] at hsn
    simp only [readStrAt] at hsn
    obtain ⟨r1, hr1, hspec1⟩ := read_str8_spec L hL block hb t.end htn.2.1
    simp only [uncurry_apply_pair, hr1, bind_ok]
    cases r1 with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, ↓reduceIte, hsn, hspec1]
    | Ok value =>
      obtain ⟨t1, n2⟩ := value
      obtain ⟨sv_ok⟩ := hspec1
      have hs1 := sv_ok.reads8
      have hne2 := sv_ok.nextEq
      subst hne2
      have hlt1 := sv_ok.lt
      have ht := sv_ok.holds
      simp only [lift, bind_ok, bit16, uncurry_apply_pair]
      refine ⟨_, rfl, ⟨{
        spec := Qpack.Rep.literal (x.val / 16 % 2 == 1) sn_ok.str sv_ok.str
        parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, ↓reduceIte, hsn, hs1]
        holds := ⟨{ nameBytes := sn_ok.str, value := sv_ok.str, nameHolds := htn, valueHolds := ht, specEq := rfl }⟩
        lt := by omega
        le := ht.2.1
      }⟩⟩

/-- Section 4.5.3, `0001` and a post-Base index. -/
theorem read_post_base_indexed_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (here : Usize) (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h1 : ¬ x.val ≥ 0x80) (h2 : ¬ x.val ≥ 0x40) (h3 : ¬ x.val ≥ 0x20) (h4 : x.val ≥ 0x10) :
    ∃ r, decoder.read_post_base_indexed block here L = ok r ∧ RepResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .fieldIndex block here 4#u8 ⟨4, by decide, by decide⟩
    rfl (Nat.le_of_lt hat)
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_post_base_indexed
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    refine ⟨_, rfl, ?_⟩
    simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, h4, ↓reduceIte]
    simp only at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, hlt, hle⟩ := hspec
    simp only at hs
    simp only [uncurry_apply_pair]
    refine ⟨_, rfl, ⟨{
      spec := Qpack.Rep.indexed (.postBase v.val)
      parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, h4, ↓reduceIte, hs]
      holds := rfl, lt := hlt, le := hle
    }⟩⟩

/-- Section 4.5.5, `0000 N`, a post-Base name index, then the value. -/
theorem read_post_base_name_reference_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h1 : ¬ x.val ≥ 0x80) (h2 : ¬ x.val ≥ 0x40) (h3 : ¬ x.val ≥ 0x20) (h4 : ¬ x.val ≥ 0x10) :
    ∃ r, decoder.read_post_base_name_reference block here x L = ok r ∧ RepResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .fieldIndex block here 3#u8 ⟨3, by decide, by decide⟩
    rfl (Nat.le_of_lt hat)
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_post_base_name_reference
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    refine ⟨_, rfl, ?_⟩
    simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, h4, ↓reduceIte]
    simp only at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, hlt, hle⟩ := hspec
    simp only at hs
    obtain ⟨r1, hr1, hspec1⟩ := read_str8_spec L hL block hb next hle
    simp only [uncurry_apply_pair, hr1, bind_ok]
    cases r1 with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [RepResult, hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, h4, ↓reduceIte, hs,
        hspec1]
    | Ok value =>
      obtain ⟨t, n2⟩ := value
      obtain ⟨sv_ok⟩ := hspec1
      have hs1 := sv_ok.reads8
      have hne := sv_ok.nextEq
      subst hne
      have hlt1 := sv_ok.lt
      have ht := sv_ok.holds
      simp only [lift, bind_ok, bit8, uncurry_apply_pair]
      refine ⟨_, rfl, ⟨{
        spec := Qpack.Rep.literalRef (x.val / 8 % 2 == 1) (.postBase v.val) sv_ok.str
        parses := by simp only [hcons, Qpack.parseRep, oct_toNat, h1, h2, h3, h4, ↓reduceIte, hs, hs1]
        holds := ⟨sv_ok.str, ht, rfl⟩
        lt := by omega
        le := ht.2.1
      }⟩⟩

theorem read_representation_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max)
    (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_representation block here L = ok r ∧ RepResult L block here r := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block here (by simpa using hat))
  have hxl := u8_lt x
  unfold decoder.read_representation
  simp only [hx, bind_ok, lift, bit128, bit64, bit32, bit16]
  by_cases c1 : x.val ≥ 0x80
  · have hc : (x.val / 128 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_indexed_spec L hL block here hat x hxv c1
  have hc1 : (x.val / 128 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : x.val ≥ 0x40
  · have hc : (x.val / 64 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_name_reference_spec L hL block hb here hat x hxv c1 c2
  have hc2 : (x.val / 64 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : x.val ≥ 0x20
  · have hc : (x.val / 32 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_literal_spec L hL block hb here hat x hxv c1 c2 c3
  have hc3 : (x.val / 32 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : x.val ≥ 0x10
  · have hc : (x.val / 16 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_post_base_indexed_spec L hL block here hat x hxv c1 c2 c3 c4
  have hc4 : (x.val / 16 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc4, Bool.false_eq_true, ↓reduceIte]
  exact read_post_base_name_reference_spec L hL block hb here hat x hxv c1 c2 c3 c4

/-! ## Encoder instructions -/

/-- Section 4.3.2, `1 T`, a name index, then the value. -/
theorem read_insert_name_ref_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h : x.val ≥ 0x80) :
    ∃ r, decoder.read_insert_name_ref block here x L = ok r ∧ InstrResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .nameIndex block here 6#u8 ⟨6, by decide, by decide⟩
    rfl (Nat.le_of_lt hat)
  rw [hcons, readIntAt_cons] at hspec
  unfold decoder.read_insert_name_ref
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    refine ⟨_, rfl, ?_⟩
    simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, h, ↓reduceIte]
    simp only at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, hlt, hle⟩ := hspec
    simp only at hs
    obtain ⟨r1, hr1, hspec1⟩ := read_str8_spec L hL block hb next hle
    simp only [uncurry_apply_pair, hr1, bind_ok]
    cases r1 with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, h, ↓reduceIte, hs, hspec1]
    | Ok value =>
      obtain ⟨t, n2⟩ := value
      obtain ⟨sv_ok⟩ := hspec1
      have hs1 := sv_ok.reads8
      have hne := sv_ok.nextEq
      subst hne
      have hlt1 := sv_ok.lt
      have ht := sv_ok.holds
      simp only [lift, bind_ok, bit64]
      cases hc : (x.val / 64 % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
        refine ⟨_, rfl, ⟨{
          spec := Qpack.EncoderInstr.insertNameRef (.dynamic v.val) sv_ok.str
          parses := by
            simp only [hcons, Qpack.parseEncoderInstr, oct_toNat, h, ↓reduceIte, hs, hs1,
              hc, Bool.false_eq_true]
          holds := ⟨sv_ok.str, ht, rfl⟩
          lt := by omega
          le := ht.2.1
        }⟩⟩
      · simp only [↓reduceIte, uncurry_apply_pair]
        refine ⟨_, rfl, ⟨{
          spec := Qpack.EncoderInstr.insertNameRef (.static v.val) sv_ok.str
          parses := by simp only [hcons, Qpack.parseEncoderInstr, oct_toNat, h, ↓reduceIte, hs, hs1, hc]
          holds := ⟨sv_ok.str, ht, rfl⟩
          lt := by omega
          le := ht.2.1
        }⟩⟩

/-- Section 4.3.3, `01`, the name, then the value. -/
theorem read_insert_literal_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize)
    (hat : here.val < block.val.length) (x : U8) (hx : x = block.val[here.val])
    (h1 : ¬ x.val ≥ 0x80) (h2 : x.val ≥ 0x40) :
    ∃ r, decoder.read_insert_literal block here L = ok r ∧ InstrResult L block here r := by
  have hcons := octs_drop_cons block here hat
  rw [← hx] at hcons
  obtain ⟨r, hr, hspec⟩ := read_str_spec L hL block hb here 6#u8 6 (by simp) rfl
    (Nat.le_of_lt hat)
  unfold decoder.read_insert_literal
  simp only [hr, bind_ok]
  cases r with
  | Err f =>
    rw [hcons] at hspec
    refine ⟨_, rfl, ?_⟩
    simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, h1, h2, ↓reduceIte]
    simp only [readStrAt] at hspec
    simp only [hspec]
  | Ok found =>
    obtain ⟨t, n1⟩ := found
    obtain ⟨sn_ok⟩ := hspec
    have hsn := sn_ok.reads
    have hne1 := sn_ok.nextEq
    subst hne1
    have hlt := sn_ok.lt
    have htn := sn_ok.holds
    rw [hcons] at hsn
    simp only [readStrAt] at hsn
    obtain ⟨r1, hr1, hspec1⟩ := read_str8_spec L hL block hb t.end htn.2.1
    simp only [uncurry_apply_pair, hr1, bind_ok]
    cases r1 with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, h1, h2, ↓reduceIte, hsn,
        hspec1]
    | Ok value =>
      obtain ⟨t1, n2⟩ := value
      obtain ⟨sv_ok⟩ := hspec1
      have hs1 := sv_ok.reads8
      have hne2 := sv_ok.nextEq
      subst hne2
      have hlt1 := sv_ok.lt
      have ht := sv_ok.holds
      simp only [uncurry_apply_pair]
      refine ⟨_, rfl, ⟨{
        spec := Qpack.EncoderInstr.insertLiteral sn_ok.str sv_ok.str
        parses := by simp only [hcons, Qpack.parseEncoderInstr, oct_toNat, h1, h2, ↓reduceIte, hsn, hs1]
        holds := ⟨{ nameBytes := sn_ok.str, value := sv_ok.str, nameHolds := htn, valueHolds := ht, specEq := rfl }⟩
        lt := by omega
        le := ht.2.1
      }⟩⟩

theorem read_instruction_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max)
    (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_instruction block here L = ok r ∧ InstrResult L block here r := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block here (by simpa using hat))
  have hxl := u8_lt x
  have hcons := octs_drop_cons block here hat
  rw [← hxv] at hcons
  unfold decoder.read_instruction
  simp only [hx, bind_ok, lift, bit128, bit64, bit32]
  by_cases c1 : x.val ≥ 0x80
  · have hc : (x.val / 128 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_insert_name_ref_spec L hL block hb here hat x hxv c1
  have hc1 : (x.val / 128 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : x.val ≥ 0x40
  · have hc : (x.val / 64 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    exact read_insert_literal_spec L hL block hb here hat x hxv c1 c2
  have hc2 : (x.val / 64 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : x.val ≥ 0x20
  · -- Section 4.3.1, `001` and the capacity
    have hc : (x.val / 32 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, ↓reduceIte]
    obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .capacity block here 5#u8
      ⟨5, by decide, by decide⟩ rfl (Nat.le_of_lt hat)
    rw [hcons, readIntAt_cons] at hspec
    simp only [hr, bind_ok]
    cases r with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, c1, c2, c3, ↓reduceIte]
      simp only at hspec
      simp only [hspec]
    | Ok found =>
      obtain ⟨v, next⟩ := found
      obtain ⟨hs, hlt, hle⟩ := hspec
      simp only at hs
      simp only [uncurry_apply_pair]
      refine ⟨_, rfl, ⟨{
        spec := Qpack.EncoderInstr.setCapacity v.val
        parses := by simp only [hcons, Qpack.parseEncoderInstr, oct_toNat, c1, c2, c3, ↓reduceIte, hs]
        holds := rfl, lt := hlt, le := hle
      }⟩⟩
  · -- Section 4.3.4, `000` and a relative index
    have hc3 : (x.val / 32 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [hc3, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .duplicateIndex block here 5#u8
      ⟨5, by decide, by decide⟩ rfl (Nat.le_of_lt hat)
    rw [hcons, readIntAt_cons] at hspec
    simp only [hr, bind_ok]
    cases r with
    | Err f =>
      refine ⟨_, rfl, ?_⟩
      simp only [InstrResult, hcons, Qpack.parseEncoderInstr, oct_toNat, c1, c2, c3, ↓reduceIte]
      simp only at hspec
      simp only [hspec]
    | Ok found =>
      obtain ⟨v, next⟩ := found
      obtain ⟨hs, hlt, hle⟩ := hspec
      simp only at hs
      simp only [uncurry_apply_pair]
      refine ⟨_, rfl, ⟨{
        spec := Qpack.EncoderInstr.duplicate v.val
        parses := by simp only [hcons, Qpack.parseEncoderInstr, oct_toNat, c1, c2, c3, ↓reduceIte, hs]
        holds := rfl, lt := hlt, le := hle
      }⟩⟩

/-! ## Decoder instructions -/

theorem read_feedback_spec (L : decoder.Limits) (hL : Valid L) (block : Slice U8)
    (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_feedback block here L = ok r ∧
      match r with
      | .Ok (i, next) => Qpack.parseDecoderInstr (limitsOf L) (octs (block.val.drop here.val)) =
            .ok (feedbackOf i, octs (block.val.drop next.val)) ∧
          here.val < next.val ∧ next.val ≤ block.val.length
      | .Err f => Qpack.parseDecoderInstr (limitsOf L) (octs (block.val.drop here.val)) = .error (failOf f) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block here (by simpa using hat))
  have hcons := octs_drop_cons block here hat
  rw [← hxv] at hcons
  have hxl := u8_lt x
  unfold decoder.read_feedback
  simp only [hx, bind_ok, lift, bit128, bit64]
  simp only [hcons, Qpack.parseDecoderInstr, oct_toNat]
  by_cases c1 : x.val ≥ 0x80
  · have hc : (x.val / 128 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, c1, ↓reduceIte]
    obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .streamId block here 7#u8 ⟨7, by decide, by decide⟩
      rfl (by omega)
    rw [hcons, readIntAt_cons] at hspec
    simp only [hr, bind_ok]
    cases r with
    | Ok found =>
      obtain ⟨v, next⟩ := found
      obtain ⟨hs, h1, h2⟩ := hspec
      simp only at hs
      refine ⟨_, rfl, ?_⟩
      exact ⟨by simp only [hs, feedbackOf], h1, h2⟩
    | Err f =>
      simp only at hspec
      exact ⟨_, rfl, by simp only [hspec]⟩
  have hc1 : (x.val / 128 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc1, c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : x.val ≥ 0x40
  · have hc : (x.val / 64 % 2 == 1) = true := by simp only [beq_iff_eq]; omega
    simp only [hc, c2, ↓reduceIte]
    obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .streamId block here 6#u8 ⟨6, by decide, by decide⟩
      rfl (by omega)
    rw [hcons, readIntAt_cons] at hspec
    simp only [hr, bind_ok]
    cases r with
    | Ok found =>
      obtain ⟨v, next⟩ := found
      obtain ⟨hs, h1, h2⟩ := hspec
      simp only at hs
      refine ⟨_, rfl, ?_⟩
      exact ⟨by simp only [hs, feedbackOf], h1, h2⟩
    | Err f =>
      simp only at hspec
      exact ⟨_, rfl, by simp only [hspec]⟩
  have hc2 : (x.val / 64 % 2 == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hc2, c2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r, hr, hspec⟩ := read_int_spec L hL .increment block here 6#u8 ⟨6, by decide, by decide⟩
    rfl (by omega)
  rw [hcons, readIntAt_cons] at hspec
  simp only [hr, bind_ok]
  cases r with
  | Ok found =>
    obtain ⟨v, next⟩ := found
    obtain ⟨hs, h1, h2⟩ := hspec
    simp only at hs
    refine ⟨_, rfl, ?_⟩
    exact ⟨by simp only [hs, feedbackOf], h1, h2⟩
  | Err f =>
    simp only at hspec
    exact ⟨_, rfl, by simp only [hspec]⟩

end QpackRefines
