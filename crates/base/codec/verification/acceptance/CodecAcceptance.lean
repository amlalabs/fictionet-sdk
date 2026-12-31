import RfcAcceptance
import CodecRfc.Checksum
import CodecRfc.Numbers
import CodecRfc.Span

/-! # RFC acceptance: codec's building blocks

The top theorems of `codec/verification` (`CodecRfc`), each checked against
the wire prelude (`codec/verification/prelude`, `WirePrelude`), the RFC spec
every `rfc/` package builds on: the Internet checksum of RFC 1071, unsigned
numbers in network and little-endian byte order, and spans. Each mutant
gives a wrong answer that the prelude rules out on one concrete input; the
checksum's uses the first example of RFC 1071 section 3. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_codec

namespace CodecAcceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- RFC 1071 section 3 gives the bytes 00 01 f2 03 f4 f5 f6 f7 in its first example.
The row "Final Swap: dd f2 ddf2 ddf2" in RFC 1071 section 3 gives the one's-complement
sum ddf2, so the checksum is 220d. -/
def rfc1071 : List U8 := [0x00#u8, 0x01#u8, 0xf2#u8, 0x03#u8, 0xf4#u8, 0xf5#u8, 0xf6#u8, 0xf7#u8]

theorem rfc1071_checksum : Wire.internetChecksum rfc1071 = 0x220d := by decide +kernel

#rfc_acceptance CodecRfc.Checksum.internet_rfc
  (witness := ⟨sl rfc1071, trivial⟩)
  (mutant checksum.internet := fun _ => ok 0#u16)
  (refutes := fun claim => by
    have h := claim (sl rfc1071)
    simp only [WP.spec_ok] at h
    have h2 : (sl rfc1071).val = rfc1071 := rfl
    rw [h2, rfc1071_checksum] at h
    exact absurd h (by decide))
  (pin := 9672550124329765814)

#rfc_acceptance CodecRfc.Checksum.internet_calls_rfc
  (witness := ⟨[.inr (sl rfc1071)], trivial⟩)
  (mutant checksum.Internet.value := fun _ => ok 0#u16)
  (refutes := fun claim => by
    have h := claim []
    simp only [CodecMeaning.new_spec, bind_ok, List.foldlM_nil, pure_tc_eq, WP.spec_ok,
      List.flatMap_nil] at h
    exact absurd h (by decide +kernel))
  (pin := 9965534412520846855)

#rfc_acceptance CodecRfc.Numbers.be_number_rfc
  (witness := ⟨sl [0x12#u8, 0x34#u8], by decide, trivial⟩)
  (mutant parse.Be.Insts.Fictionet_codecParseEndian.number := fun _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim (sl [1#u8]) (by decide)
    simp only [WP.spec_ok] at h
    exact absurd h (by decide +kernel))
  (pin := 15751158843271982977)

#rfc_acceptance CodecRfc.Numbers.le_number_rfc
  (witness := ⟨sl [0x34#u8, 0x12#u8], by decide, trivial⟩)
  (mutant parse.Le.Insts.Fictionet_codecParseEndian.number := fun _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim (sl [1#u8]) (by decide)
    simp only [WP.spec_ok] at h
    exact absurd h (by decide +kernel))
  (pin := 14833555904904076656)

#rfc_acceptance CodecRfc.Numbers.uint_read_be_rfc
  (witness := ⟨2#usize, sl [0x12#u8, 0x34#u8], trivial⟩)
  (mutant parse.Uint.read := fun _ _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim 1#usize (sl [5#u8])
    have hc : (1#usize : Usize).val ≠ 0 ∧ (1#usize : Usize).val ≤ 8 ∧
        (1#usize : Usize).val ≤ (sl [5#u8]).val.length := by
      simp only [sl, Slice.from_val, List.length_singleton]
      refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
    beta_reduce at h
    simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h
    rw [Result.ok.injEq] at h
    exact absurd h (by simp))
  (pin := 16758370622761402135)

#rfc_acceptance CodecRfc.Numbers.uint_read_le_rfc
  (witness := ⟨2#usize, sl [0x34#u8, 0x12#u8], trivial⟩)
  (mutant parse.Uint.read := fun _ _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim 1#usize (sl [5#u8])
    have hc : (1#usize : Usize).val ≠ 0 ∧ (1#usize : Usize).val ≤ 8 ∧
        (1#usize : Usize).val ≤ (sl [5#u8]).val.length := by
      simp only [sl, Slice.from_val, List.length_singleton]
      refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
    beta_reduce at h
    simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h
    rw [Result.ok.injEq] at h
    exact absurd h (by simp))
  (pin := 14822995271572193632)

#rfc_acceptance CodecRfc.Numbers.uint_bytes_be_rfc
  (witness := ⟨2#usize, by scalar_tac, [0x12#u8, 0x34#u8], by simp, trivial⟩)
  (mutant parse.Uint.Insts.Fictionet_codecParseParseTUintError.next := fun _ _ s => ok (none, s))
  (refutes := fun claim => by
    obtain ⟨s, t, -, h, -⟩ := claim 1#usize (by scalar_tac) [5#u8] (by simp)
    have h1 := (h (by simp)).2
    beta_reduce at h1
    rw [Result.ok.injEq] at h1
    simp at h1)
  (pin := 12739488622903837753)

#rfc_acceptance CodecRfc.Numbers.uint_bytes_le_rfc
  (witness := ⟨2#usize, by scalar_tac, [0x34#u8, 0x12#u8], by simp, trivial⟩)
  (mutant parse.Uint.Insts.Fictionet_codecParseParseTUintError.next := fun _ _ s => ok (none, s))
  (refutes := fun claim => by
    obtain ⟨s, t, -, h, -⟩ := claim 1#usize (by scalar_tac) [5#u8] (by simp)
    have h1 := (h (by simp)).2
    beta_reduce at h1
    rw [Result.ok.injEq] at h1
    simp at h1)
  (pin := 13645306578555237602)

theorem put_new_be : emit.PutUint.new parse.Be 2#usize 0x1234#u64 = ok ⟨0x1234#u64, 0#u8, ()⟩ := by
  unfold emit.PutUint.new emit.PutUint.WIDTH
  simp [massert]

theorem put_new_le : emit.PutUint.new parse.Le 2#usize 0x1234#u64 = ok ⟨0x1234#u64, 0#u8, ()⟩ := by
  unfold emit.PutUint.new emit.PutUint.WIDTH
  simp [massert]

#rfc_acceptance CodecRfc.Numbers.put_uint_be_rfc
  (witness := ⟨2#usize, 0x1234#u64, ⟨0x1234#u64, 0#u8, ()⟩, put_new_be, [sl [0#u8, 0#u8]], trivial⟩)
  (mutant emit.PutUint.Insts.Fictionet_codecEmitEmit.emit := fun _ e out => ok ((0#usize, true), e, out))
  (refutes := fun claim => by
    obtain ⟨e', h⟩ := claim 2#usize 0x1234#u64 _ put_new_be [sl [0#u8, 0#u8]]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok, bind_tc_ok, pure_tc_eq] at h
    rw [Result.ok.injEq] at h
    have h1 := congrArg Prod.fst h
    simp [Wire.beBytes, sl] at h1)
  (pin := 16190624968841080046)

#rfc_acceptance CodecRfc.Numbers.put_uint_le_rfc
  (witness := ⟨2#usize, 0x1234#u64, ⟨0x1234#u64, 0#u8, ()⟩, put_new_le, [sl [0#u8, 0#u8]], trivial⟩)
  (mutant emit.PutUint.Insts.Fictionet_codecEmitEmit.emit := fun _ e out => ok ((0#usize, true), e, out))
  (refutes := fun claim => by
    obtain ⟨e', h⟩ := claim 2#usize 0x1234#u64 _ put_new_le [sl [0#u8, 0#u8]]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok, bind_tc_ok, pure_tc_eq] at h
    rw [Result.ok.injEq] at h
    have h1 := congrArg Prod.fst h
    simp [Wire.leBytes, sl] at h1)
  (pin := 2666737053944007692)

#rfc_acceptance CodecRfc.Span.span_of_rfc
  (witness := ⟨⟨0#usize, 1#usize⟩, sl [7#u8], trivial⟩)
  (mutant parse.Span.of := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim ⟨0#usize, 1#usize⟩ (sl [7#u8]))
    simp only [WP.spec_ok] at h
    have hin : (0#usize : Usize).val ≤ (1#usize : Usize).val ∧
        (1#usize : Usize).val ≤ (sl [7#u8]).val.length := by
      simp only [sl, Slice.from_val, List.length_singleton]
      constructor <;> scalar_tac
    exact absurd (h.1.mpr hin) (by simp))
  (pin := 18311050733023944154)

#rfc_acceptance CodecRfc.Span.span_shifted_rfc
  (witness := ⟨⟨0#usize, 1#usize⟩, 2#usize, trivial⟩)
  (mutant parse.Span.shifted := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim ⟨0#usize, 1#usize⟩ 2#usize)
    simp only [WP.spec_ok] at h
    have hfit : (0#usize : Usize).val + (2#usize : Usize).val ≤ Usize.max ∧
        (1#usize : Usize).val + (2#usize : Usize).val ≤ Usize.max := by
      constructor <;> scalar_tac
    exact absurd (h.1.mpr hfit) (by simp))
  (pin := 1658698494702563602)

#rfc_coverage (spec := WirePrelude)
  Wire.internetChecksum => CodecRfc.Checksum.internet_rfc
  Wire.onesSum => CodecRfc.Checksum.internet_rfc
  Wire.words16 => CodecRfc.Checksum.internet_rfc
  Wire.foldCarries => CodecRfc.Checksum.internet_rfc
  Wire.beNat => CodecRfc.Numbers.uint_read_be_rfc
  Wire.leNat => CodecRfc.Numbers.uint_read_le_rfc
  Wire.beBytes => CodecRfc.Numbers.put_uint_be_rfc
  Wire.leBytes => CodecRfc.Numbers.put_uint_le_rfc
  Wire.byte => CodecRfc.Numbers.put_uint_be_rfc
  Wire.Span.of => CodecRfc.Span.span_of_rfc
  Wire.Span.len => CodecRfc.Span.span_of_rfc
  Wire.Span.shift => CodecRfc.Span.span_shifted_rfc

end CodecAcceptance
