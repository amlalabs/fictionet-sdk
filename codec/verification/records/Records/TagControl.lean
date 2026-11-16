import CodecMeaning.Bits
import CodecMeaning.List
import FictionetProtoLink

/-! # Ethernet tag control

`protocols/link/src/ethernet.rs` declares the 802.1Q tag control with
`layout!` over a big-endian `u16`:

```
pub struct TagControl: u16 be {
    priority: 3,
    drop_eligible: 1,
    vlan: 12 where (0..=4094, else Flaw::Tag),
}
```

It reads what its number reads, split into the number's bit ranges, most
significant first: `priority` is bits 13 to 15, `drop_eligible` bit 12,
`vlan` bits 0 to 11, and a `vlan` of 4095 refuses `Tag`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Library Wire

namespace CodecMeaning.TagControl

local notation "TCL" =>
  ethernet.TagControl.Insts.Fictionet_codecLayoutLayoutATagControlFlawParserPutUintBe2Flaw
local notation "U16Be" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian

/-- What the fields of a number are: its bit ranges, most significant first,
and the `vlan` rule. -/
def split (n : U16) : Except error.Flaw ethernet.TagControl :=
  if bitsField n.val 0 12 ≤ 4094 then
    .ok { priority := uintOf .U16 (bitsField n.val 13 3),
          drop_eligible := uintOf .U16 (bitsField n.val 12 1),
          vlan := uintOf .U16 (bitsField n.val 0 12) }
  else .error .Tag

/-- What `TagControl` reads: a big-endian `u16`, split. -/
def tagControlReads : Bytes → Verdict ethernet.TagControl error.Flaw :=
  bitsReads (uintReads 2#usize beNat 65535 (uintOf .U16)) uintFlaw .Size split

theorem bitsField_lt (n below width : Nat) : bitsField n below width < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem cast_bits (r : U64) (w : Nat) (hw : w ≤ 16) (hr : r.val < 2 ^ w) :
    (UScalar.cast .U16 r).val = r.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have : 2 ^ w ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hw
  simp only [UScalarTy.numBits]
  omega

theorem uintOf_u16 (u : U16) (n : Nat) (hn : n < 2 ^ 16) (h : u.val = n) : u = uintOf .U16 n :=
  UScalar.eq_of_val_eq (by rw [h, uintOf_val]; simp only [UScalarTy.numBits]; omega)

/-- The code's `split` computes `split`. -/
theorem split_eq (n : U16) :
    ethernet.TagControl.CODEC.Parser.split n = ok (match split n with
      | .ok s => .Ok s
      | .error e => .Err e) := by
  have hB : ethernet.TagControl.CODEC.BITS = 16#u32 := by
    unfold ethernet.TagControl.CODEC.BITS; rfl
  have h13 : core.num.U32.saturating_sub 16#u32 3#u32 = 13#u32 := by rfl
  have h12 : core.num.U32.saturating_sub 13#u32 1#u32 = 12#u32 := by rfl
  have h0 : core.num.U32.saturating_sub 12#u32 12#u32 = 0#u32 := by rfl
  have hw : (core.convert.num.FromU64U16.from n).val = n.val := core.convert.num.FromU64U16.from_val_eq n
  obtain ⟨p, hp, hpv⟩ := bits_of_spec (core.convert.num.FromU64U16.from n) 13#u32 3#u32
    (by decide) (by decide)
  obtain ⟨d, hd, hdv⟩ := bits_of_spec (core.convert.num.FromU64U16.from n) 12#u32 1#u32
    (by decide) (by decide)
  obtain ⟨v, hv, hvv⟩ := bits_of_spec (core.convert.num.FromU64U16.from n) 0#u32 12#u32
    (by decide) (by decide)
  rw [hw] at hpv hdv hvv
  have hpc := cast_bits p 3 (by omega) (by rw [hpv]; exact bitsField_lt _ _ _)
  have hdc := cast_bits d 1 (by omega) (by rw [hdv]; exact bitsField_lt _ _ _)
  have hvc := cast_bits v 12 (by omega) (by rw [hvv]; exact bitsField_lt _ _ _)
  have hvlt := bitsField_lt n.val 0 12
  have hP : UScalar.cast .U16 p = uintOf .U16 (bitsField n.val 13 3) :=
    uintOf_u16 _ _ (by have := bitsField_lt n.val 13 3; omega) (by rw [hpc]; exact hpv)
  have hD : UScalar.cast .U16 d = uintOf .U16 (bitsField n.val 12 1) :=
    uintOf_u16 _ _ (by have := bitsField_lt n.val 12 1; omega) (by rw [hdc]; exact hdv)
  have hV : UScalar.cast .U16 v = uintOf .U16 (bitsField n.val 0 12) :=
    uintOf_u16 _ _ (by omega) (by rw [hvc]; exact hvv)
  unfold ethernet.TagControl.CODEC.Parser.split
  simp only [lift, bind_ok, hB, h13, h12, h0, hp, hd, hv]
  by_cases hr : bitsField n.val 0 12 ≤ 4094
  · have hle : UScalar.cast .U16 v ≤ 4094#u16 := by
      show (UScalar.cast .U16 v).val ≤ (4094#u16 : U16).val
      rw [hvc, hvv]; exact hr
    have hge : (0#u16 : U16) ≤ UScalar.cast .U16 v := by
      show (0#u16 : U16).val ≤ (UScalar.cast .U16 v).val
      exact Nat.zero_le _
    rw [hV] at hle hge
    simp only [hP, hD, hV, hle, hge, ↓reduceIte, split, hr, bind_ok]
  · have hle : ¬ UScalar.cast .U16 v ≤ 4094#u16 := by
      intro h
      apply hr
      have : (UScalar.cast .U16 v).val ≤ (4094#u16 : U16).val := h
      rw [hvc, hvv] at this
      exact this
    rw [hV] at hle
    simp [hP, hD, hV, hle, split, hr]

/-! ## The parser -/

local notation "PT" => layoutParser TCL
local notation "UM" => layoutParser U16Be

/-- A `Uint<2, Be, u16>` at its start. -/
def uintStart : parse.Uint parse.Be U16 2#usize :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

theorem uint_start : (U16Be).parser = ok uintStart := rfl

theorem uint_law : Lawful (U16Be).parseBytewiseInst (UM).full (UM).byte :=
  uint_lawful 2#usize _ _ be_push.total
    (by obtain ⟨m, hm, _⟩ := u16_number.max_eq; exact ⟨m, hm⟩) u16_number.total

/-- What `TagControl` gives for an output of its number. -/
def outOf : core.result.Result (parse.Fed U16) parse.UintError →
    core.result.Result (parse.Fed ethernet.TagControl) error.Flaw
  | .Ok (.Last v) => match split v with
    | .ok s => .Ok (.Last s)
    | .error e => .Err e
  | .Ok (.More _) => .Err .Size
  | .Err e => .Err (uintFlaw e)

theorem tc_full (P : ethernet.TagControl.CODEC.Parser) : (PT).full P = P.given :=
  fullMeaning_of_eq _ _ _ rfl

/-- A byte into a `TagControl` that has given nothing: its number takes it,
and its number's output, if any, is split. -/
theorem tc_byte_eq (P : ethernet.TagControl.CODEC.Parser) (hg : P.given = false) (b : U8)
    (o : Option (core.result.Result (parse.Fed U16) parse.UintError)) (σ' : parse.Uint parse.Be U16 2#usize)
    (hn : (UM).next ((UM).byte P.number b) = ok (o, σ')) :
    ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte P b = ok (
      match o with
      | none => { P with number := σ' }
      | some r => ({ number := σ', out := some (outOf r), given := true } : ethernet.TagControl.CODEC.Parser)) := by
  have hn' : parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next ((UM).byte P.number b) = ok (o, σ') := hn
  simp only [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte,
    ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full,
    ethernet.TagControl.CODEC.Parser.advance_byte, bind_ok, hg, Bool.false_eq_true, ↓reduceIte]
  rw [show fictionet_codec.parse.Uint.Insts.Fictionet_codecParseBytewise.byte
      fictionet_codec.parse.Be.Insts.Fictionet_codecParseEndian
      fictionet_codec.U16.Insts.Fictionet_codecParseNumber P.number b = ok ((UM).byte P.number b) from
    uint_law.byte_eq P.number b]
  simp only [bind_ok]
  rw [hn']
  simp only [bind_ok, uncurry_apply_pair]
  rcases o with _ | r
  · rfl
  · rcases r with (v | v) | e
    · simp [core.convert.IntoFrom.into, outOf]
    · simp only [outOf]
      rw [split_eq v]
      cases split v <;> simp
    · simp [outOf, uintFlaw, core.convert.IntoFrom.into,
        error.Flaw.Insts.CoreConvertFromUintError.from]
      cases e <;> simp [lift]

theorem tc_byte (σ : parse.Uint parse.Be U16 2#usize) (b : U8)
    (o : Option (core.result.Result (parse.Fed U16) parse.UintError)) (σ' : parse.Uint parse.Be U16 2#usize)
    (hn : (UM).next ((UM).byte σ b) = ok (o, σ')) :
    (PT).byte { number := σ, out := none, given := false } b =
      match o with
      | none => ({ number := σ', out := none, given := false } : ethernet.TagControl.CODEC.Parser)
      | some r => ({ number := σ', out := some (outOf r), given := true } : ethernet.TagControl.CODEC.Parser) := by
  apply byteMeaning_of_eq
  refine (tc_byte_eq { number := σ, out := none, given := false } rfl b o σ' hn).trans ?_
  cases o <;> rfl

theorem tc_lawful : Lawful (PT).bytes (PT).full (PT).byte :=
  lawful_default _ _ (fun P => by rw [tc_full]; rfl) (fun P b => by
    cases hg : P.given
    · obtain ⟨⟨o, σ'⟩, hn⟩ := uint_next_total 2#usize ((UM).byte P.number b)
      exact ⟨_, tc_byte_eq P hg b o σ' hn⟩
    · refine ⟨P, ?_⟩
      show ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte P b = ok P
      simp [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte,
        ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full, hg]) rfl

theorem uint_empty : uintReads 2#usize beNat 65535 (uintOf .U16) [] = .short .nothing := by
  simp [uintReads]

theorem uint_one (b0 : U8) :
    uintReads 2#usize beNat 65535 (uintOf .U16) [b0] = .short (.refuse .Cut) := by
  simp [uintReads]

theorem uint_two (b0 b1 : U8) (rest : Bytes) :
    uintReads 2#usize beNat 65535 (uintOf .U16) (b0 :: b1 :: rest) =
      .last (uintOf .U16 (beNat [b0, b1])) 2 := by
  have := beNat_lt [b0, b1]
  simp only [List.length_cons, List.length_nil] at this
  simp [uintReads]
  omega

theorem tc_next_open (P : ethernet.TagControl.CODEC.Parser) (ho : P.out = none) :
    (PT).next P = ok (none, P) := by
  show ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSourceResultFedTagControlFlaw.next P = _
  cases P
  simp_all [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSourceResultFedTagControlFlaw.next,
    core.option.Option.take]

theorem tc_next (P : ethernet.TagControl.CODEC.Parser) :
    (PT).next P = ok (P.out, { P with out := none }) := by
  show ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSourceResultFedTagControlFlaw.next P = _
  simp [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSourceResultFedTagControlFlaw.next,
    core.option.Option.take]

/-- `TagControl`, from its parser, reads `tagControlReads`: a big-endian
`u16` split into `priority` (bits 13 to 15), `drop_eligible` (bit 12) and
`vlan` (bits 0 to 11), a `vlan` of 4095 refusing `Tag`. -/
theorem tag_control_reads (s : ethernet.TagControl.CODEC.Parser) (hs : (TCL).parser = ok s) :
    (PT).ReadsFrom s tagControlReads := by
  have hs' : s = { number := uintStart, out := none, given := false } := by
    simp only [ethernet.TagControl.Insts.Fictionet_codecLayoutLayoutATagControlFlawParserPutUintBe2Flaw.parser,
      show layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser parse.Be.Insts.Fictionet_codecParseEndian = ok uintStart from rfl, bind_ok, ok.injEq] at hs
    exact hs.symm
  subst hs'
  have hU := u16_be_reads uintStart uint_start
  refine ⟨Parser.lawfulFrom_of_lawful _ tc_lawful _, fun l => ?_⟩
  -- The number's start wants a byte.
  have hstart : (UM).full uintStart = false := by
    have hm := hU.meets []
    rw [uint_empty] at hm
    obtain ⟨s1, hf1, hfull, _⟩ := hm
    simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hf1
    rw [hf1.1]; exact hfull
  have hP0 : (PT).full { number := uintStart, out := none, given := false } = false := by
    rw [tc_full]
  -- One byte: the number wants another.
  have one : ∀ b0 : U8, (UM).full ((UM).byte uintStart b0) = false ∧
      (UM).next ((UM).byte uintStart b0) = ok (none, (UM).byte uintStart b0) ∧
      (UM).Ends ((UM).byte uintStart b0) (.refuse .Cut) := by
    intro b0
    have hm := hU.meets [b0]
    rw [uint_one] at hm
    obtain ⟨s1, hf1, hfull, hn, he⟩ := hm
    simp only [Parser.feed, CodecInputProofs.feed, hstart, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hf1
    rw [← hf1.1] at hfull hn he
    exact ⟨hfull, hn, he⟩
  match l with
  | [] =>
    have hm := hU.meets []
    rw [uint_empty] at hm
    obtain ⟨s1, hf1, _, _, he⟩ := hm
    simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hf1
    rw [← hf1.1] at he
    obtain ⟨s2, s3, hst, hnx⟩ := he
    simp only [tagControlReads, bitsReads, uint_empty, Ending.bits, Parser.MeetsAt]
    refine ⟨_, by simp [Parser.feed, CodecInputProofs.feed], hP0, tc_next_open _ rfl,
      { number := s2, out := none, given := false },
      { number := s2, out := none, given := false }, ?_, tc_next_open _ rfl⟩
    show ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseParseTagControlFlaw.end _ = _
    simp only [layoutParser] at hst
    simp [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseParseTagControlFlaw.end, hst]
  | [b0] =>
    obtain ⟨hf1, hn1, he1⟩ := one b0
    obtain ⟨s2, hst⟩ := he1
    have hst' : parse.Uint.Insts.Fictionet_codecParseParseTUintError.end parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber ((UM).byte uintStart b0) = ok (.Err .Cut, s2) := hst
    have hb := tc_byte uintStart b0 none _ hn1
    simp only at hb
    simp only [tagControlReads, bitsReads, uint_one, Ending.bits, Parser.MeetsAt]
    refine ⟨{ number := (UM).byte uintStart b0, out := none, given := false }, ?_, by rw [tc_full],
      tc_next_open _ rfl, ?_⟩
    · simp [Parser.feed, CodecInputProofs.feed, hP0, hb]
    · refine ⟨{ number := s2, out := none, given := false }, ?_⟩
      show ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseParseTagControlFlaw.end _ = _
      simp [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseParseTagControlFlaw.end, hst',
        core.convert.IntoFrom.into, error.Flaw.Insts.CoreConvertFromUintError.from, uintFlaw, lift]
  | b0 :: b1 :: rest =>
    obtain ⟨hf1, hn1, _⟩ := one b0
    have hm := hU.meets (b0 :: b1 :: rest)
    rw [uint_two] at hm
    obtain ⟨_, s1, s2, hfeed, hfull, hnext⟩ := hm
    let σ1 := (UM).byte uintStart b0
    have hX : (UM).byte σ1 b1 = s1 := by
      simp only [Parser.feed, CodecInputProofs.feed, hstart, hf1, Bool.false_eq_true, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero] at hfeed
      by_cases hXf : (UM).full ((UM).byte σ1 b1) = true
      · rw [feed_full _ _ _ _ hXf] at hfeed
        exact (Prod.mk.inj hfeed).1
      · cases rest with
        | nil => simpa [CodecInputProofs.feed] using hfeed
        | cons c r =>
          exfalso
          have := feed_moves (UM) ((UM).byte σ1 b1) (c :: r) (by simpa using hXf) (by simp)
          change ((UM).feed ((UM).byte σ1 b1) (c :: r)).2.length < _ at this
          rw [show (UM).feed ((UM).byte σ1 b1) (c :: r) = (s1, c :: r) from hfeed] at this
          simp at this
    have hn2 : (UM).next ((UM).byte σ1 b1) = ok (some (.Ok (.Last (uintOf .U16 (beNat [b0, b1])))), s2) := by
      rw [hX]; exact hnext
    have hb1 := tc_byte uintStart b0 none _ hn1
    have hb2 := tc_byte σ1 b1 _ _ hn2
    simp only at hb1 hb2
    let P2 : ethernet.TagControl.CODEC.Parser :=
      { number := s2, out := some (outOf (.Ok (.Last (uintOf .U16 (beNat [b0, b1]))))), given := true }
    have hP2 : (PT).full P2 = true := by rw [tc_full]
    have hP1 : (PT).full { number := σ1, out := none, given := false } = false := by rw [tc_full]
    have hfeedT : (PT).feed { number := uintStart, out := none, given := false } (b0 :: b1 :: rest) =
        (P2, rest) := by
      simp only [Parser.feed, CodecInputProofs.feed, hP0, Bool.false_eq_true, ↓reduceIte, hb1]
      rw [show (PT).byte { number := σ1, out := none, given := false } b1 = P2 from hb2]
      exact feed_full _ _ _ _ hP2
    simp only [tagControlReads, bitsReads, uint_two]
    cases hsp : split (uintOf .U16 (beNat [b0, b1])) with
    | ok t =>
      refine ⟨by simp, P2, { P2 with out := none }, by simpa using hfeedT, hP2, ?_⟩
      rw [tc_next]
      simp [P2, outOf, hsp]
    | error e =>
      refine ⟨by simp, P2, { P2 with out := none }, by simpa using hfeedT, hP2, ?_⟩
      rw [tc_next]
      simp [P2, outOf, hsp]

#print axioms tag_control_reads

end CodecMeaning.TagControl
