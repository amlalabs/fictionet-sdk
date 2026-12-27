import QuicProofs.Top.IntegerRfc

/-! # The incremental integer reader: what each outcome means

* `integer_meaning_rfc`: what `Integer`, fed octets one at a time, has
  after the octets `l` means what the spec's incremental reader says a
  step means (`Wire.Varint.Result.Meaning`, RFC 9000 section 16): when it
  has given an integer, the whole input decodes to that integer, and the
  octets after the width it took are the input's rest, a suffix of it
  (`Wire.Varint.Result.Suffix`); when it has given nothing, the whole input
  is a valid partial integer (`Wire.Varint.Partial.Valid`: fewer octets
  than its first octet says) that does not decode yet. It gives nothing
  else. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicIntegerMeaning

/-- RFC 9000 section 16: the outcome of `Integer` after the octets `l` has
the meaning the spec's incremental reader gives a step over `l`. -/
theorem integer_meaning_rfc (l : List U8) :
    List.foldlM quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
        quic.varint.Integer.EMPTY l ⦃ s =>
      match s.out with
      | some (.Ok (.Last x)) =>
          Wire.Varint.Result.Meaning Wire.Varint.Partial.first l
            (.value x.value.val (l.drop x.width.val)) ∧
          Wire.Varint.Result.Suffix l (.value x.value.val (l.drop x.width.val))
      | none =>
          Wire.Varint.Result.Meaning Wire.Varint.Partial.first l
            (.more (match l with
              | [] => .first
              | b :: bs => .tail b bs))
      | _ => False ⦄ := by
  apply spec_mono (QuicIntegerRfc.integer_feed_rfc l)
  intro s hs
  have hm := Wire.Varint.Partial.feed_meaning Wire.Varint.Partial.first l trivial
  have hsuf := Wire.Varint.Partial.feed_suffix (Wire.Varint.Partial.first (α := U8)) l
  cases hf : Wire.Varint.Partial.feed Wire.Varint.Partial.first l with
  | more p =>
    rw [hf] at hs hm
    rw [hs]
    dsimp only
    obtain ⟨hv, hp, hd⟩ := hm
    clear hf hsuf hs
    cases l with
    | nil =>
      cases p with
      | first => exact ⟨hv, hp, hd⟩
      | tail b bs => simp [Wire.Varint.Partial.prefix] at hp
    | cons c cs =>
      cases p with
      | first => simp [Wire.Varint.Partial.prefix] at hp
      | tail b bs =>
        simp only [Wire.Varint.Partial.prefix, List.nil_append, List.cons.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨hv, by simp [Wire.Varint.Partial.prefix], hd⟩
  | value v rest =>
    rw [hf] at hs hm hsuf
    obtain ⟨x, hx, hxv, hxw⟩ := hs
    rw [hx]
    dsimp only
    obtain ⟨consumed, hl⟩ := hsuf
    have hdrop : l.drop x.width.val = rest := by
      have hc : consumed.length = x.width.val := by
        have := congrArg List.length hl
        rw [List.length_append] at this
        omega
      rw [hl, ← hc, List.drop_left]
    rw [hdrop, hxv]
    exact ⟨hm, consumed, hl⟩

end QuicIntegerMeaning
