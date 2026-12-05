import Library
import Asn1Proofs.Effect.Header

/-!
# One octet at a time through the translated header reader

Thin wrappers over `Asn1Proofs.Effect.Header` for `Asn1Header`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec Asn1Proofs.Effect

namespace Asn1HeaderSteps

export Asn1Proofs.Effect (lenAt lenDone ghAt lengthAnswer most most_val numAt numberAnswer classOf)

theorem len_full (left : U8) (first : Bool) (value : Usize) :
    ber.Length.Insts.Fictionet_codecParseBytewise.full (lenAt left first value) = ok false :=
  len_full_effect left first value

theorem len_short (b : U8) (hb : b.val < 128) :
    ∃ n : Usize, n.val = b.val ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) b =
        ok (lenDone 0#u8 false 0#usize (.Ok (.Last (.Definite n)))) :=
  len_short_effect b hb

theorem len_indefinite :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) 128#u8 =
      ok (lenDone 0#u8 false 0#usize (.Ok (.Last .Indefinite))) :=
  len_indefinite_effect

theorem len_reserved :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) 255#u8 =
      ok (lenDone 0#u8 false 0#usize (.Err .Reserved)) :=
  len_reserved_effect

theorem len_long (b : U8) (hlo : 128 < b.val) (hk : b.val < 255) :
    ∃ k : U8, k.val = b.val - 128 ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) b =
        ok (lenAt k true 0#usize) :=
  len_long_effect b hlo hk

theorem len_padded (k : U8) (hk : k.val ≠ 0) :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k true 0#usize) 0#u8 =
      ok (lenDone k true 0#usize (.Err .Padded)) :=
  len_padded_effect k hk

theorem len_cont_large (k : U8) (first : Bool) (v : Usize) (b : U8) (hk : k.val ≠ 0)
    (hb : first = true → b.val ≠ 0) (hbig : Usize.max < v.val * 256 + b.val) :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k first v) b =
      ok (lenDone k false v (.Err .Large)) :=
  len_cont_large_effect k first v b hk hb hbig

theorem len_cont (k : U8) (first : Bool) (v : Usize) (b : U8) (hk : k.val ≠ 0)
    (hfit : v.val * 256 + b.val ≤ Usize.max) (hb : first = true → b.val ≠ 0) :
    ∃ w : Usize, w.val = v.val * 256 + b.val ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k first v) b =
        ok (if k.val = 1 then
              (if w.val < 128 then lenDone (core.num.U8.saturating_sub k 1#u8) false w (.Err .Padded)
               else lenDone (core.num.U8.saturating_sub k 1#u8) false w
                 (.Ok (.Last (.Definite w))))
            else lenAt (core.num.U8.saturating_sub k 1#u8) false w) :=
  len_cont_effect k first v b hk hfit hb

theorem num_digit (v : U128) (inside : Bool) (b : U8) (hv : v.val ≤ 4294967295)
    (hpad : inside = false → b ≠ 128#u8) :
    ∃ w : U128, w.val = v.val * 128 + b.val % 128 ∧
      ber.Base128.Insts.Fictionet_codecParseBytewise.byte (numAt v inside) b =
        ok (if w.val > 4294967295 then
              { numAt v inside with given := true, out := some (.Err .Large) }
            else if 128 ≤ b.val then numAt w true
            else { numAt w false with given := true, out := some (.Ok (.Last w)) }) :=
  num_digit_effect v inside b hv hpad

theorem num_padded :
    ber.Base128.Insts.Fictionet_codecParseBytewise.byte (numAt 0#u128 false) 128#u8 =
      ok { numAt 0#u128 false with given := true, out := some (.Err .Padded) } :=
  num_padded_effect

theorem classOf_discriminant (b : U8) :
    (asn1.Class.read_discriminant (classOf b)).val.toNat = b.val / 64 :=
  classOf_discriminant_effect b

theorem gh_first (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize) (b : U8)
    (hroom : octets.val < Usize.max) :
    Nonempty (GhFirstOut tag N L octets b) :=
  gh_first_effect tag N L octets b hroom

theorem gh_idle (g : asn1.GetHeader) (h : g.phase = 3#u8) (bs : List U8) :
    bs.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok g :=
  gh_idle_effect g h bs

theorem parser_der :
    asn1.Header.parser .Der =
      ok (ghAt 0#u8 (asn1.Tag.mk .Universal false 0#u32) (numAt 0#u128 false)
        (lenAt 0#u8 false 0#usize) 0#usize) :=
  parser_der_effect

theorem gh_length_none (tag : asn1.Tag) (number : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (l : ber.Length) (hroom : octets.val < Usize.max)
    (hl : ber.Length.Insts.Fictionet_codecParseBytewise.byte L b = ok l) (hout : l.out = none) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 2#u8 tag number L octets) b =
        ok (ghAt 2#u8 tag number l o') := by
  obtain ⟨o', ho', h⟩ := gh_length_effect tag number L octets b l hroom hl
  refine ⟨o', ho', ?_⟩
  rw [h, hout]
  cases l; simp only at hout; subst hout; rfl

theorem gh_length_some (tag : asn1.Tag) (number : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (l : ber.Length) (r : core.result.Result (parse.Fed ber.Extent) ber.LengthError)
    (hroom : octets.val < Usize.max)
    (hl : ber.Length.Insts.Fictionet_codecParseBytewise.byte L b = ok l) (hout : l.out = some r) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 2#u8 tag number L octets) b =
        ok { ghAt 3#u8 tag number { l with out := none } o' with
          out := some (lengthAnswer tag r) } := by
  obtain ⟨o', ho', h⟩ := gh_length_effect tag number L octets b l hroom hl
  refine ⟨o', ho', ?_⟩
  rw [h, hout]

theorem gh_number_none (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (n : ber.Base128) (hroom : octets.val < Usize.max)
    (hn : ber.Base128.Insts.Fictionet_codecParseBytewise.byte N b = ok n) (hout : n.out = none) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 1#u8 tag N L octets) b =
        ok (ghAt 1#u8 tag n L o') := by
  obtain ⟨o', ho', h⟩ := gh_number_effect tag N L octets b n hroom hn
  refine ⟨o', ho', ?_⟩
  rw [h, hout]
  cases n; simp only at hout; subst hout; rfl

theorem gh_number_some (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (n : ber.Base128) (r : core.result.Result (parse.Fed U128) ber.Base128Error)
    (hroom : octets.val < Usize.max)
    (hn : ber.Base128.Insts.Fictionet_codecParseBytewise.byte N b = ok n) (hout : n.out = some r) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 1#u8 tag N L octets) b =
        ok (numberAnswer tag { n with out := none } L o' r) := by
  obtain ⟨o', ho', h⟩ := gh_number_effect tag N L octets b n hroom hn
  refine ⟨o', ho', ?_⟩
  rw [h, hout]

theorem fold_step {g g1 G : asn1.GetHeader} {b : U8} {rest : List U8}
    (h1 : asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g b = ok g1)
    (h2 : rest.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g1 = ok G) :
    (b :: rest).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok G := by
  simp [List.foldlM_cons, h1, h2]

end Asn1HeaderSteps
