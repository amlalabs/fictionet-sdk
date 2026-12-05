module

public import HuffmanProofs.Lemmas.Slice
public import HuffmanProofs.Top.Obligations

@[expose] public section

/-! # The top theorems, stated against the RFC spec alone

Each statement names only translated functions and the definitions of
`HuffmanProtoSpec` (RFC 7541 Section 5.2 and Appendix B). The octets the
translation handles are `U8`; the spec's are `UInt8`; the map between them,
`fun b => UInt8.ofNat b.val`, is written in each statement. The proofs use
the lemmas of the other `HuffmanRefines` modules. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- What `decodeWith` gives as the spec's error, for a translated error. -/
theorem errorOf_applies (data : List UInt8) (e : huffman.Error)
    (h : decodeWith data = .error (errorOf e)) :
    match e with
    | .Code => HuffmanErrorApplies data .eosSymbol
    | .PaddingTooLong => HuffmanErrorApplies data .paddingTooLong
    | .PaddingNotEos => HuffmanErrorApplies data .paddingNotEos := by
  have := decodeError_obligation data (errorOf e) h
  cases e <;> exact this

/-- RFC 7541 Section 5.2, decoding into a caller's buffer. `decode_into`
gives: the string the data decodes to, at the front of the buffer, the rest
of the buffer as it was; the Section 5.2 error that applies to the data;
or `Room` only when every string the data decodes to is longer than the
buffer. Every data that decodes to a string the buffer holds is decoded. -/
theorem decode_into_rfc (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧
      (match r.1 with
        | .Ok n => HuffmanDecodesTo (coded.val.map fun b => UInt8.ofNat b.val)
              ((r.2.val.take n.val).map fun b => UInt8.ofNat b.val) ∧
            r.2.val.drop n.val = room.val.drop n.val
        | .Err (.Coding .Code) =>
            HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .eosSymbol
        | .Err (.Coding .PaddingTooLong) =>
            HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .paddingTooLong
        | .Err (.Coding .PaddingNotEos) =>
            HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .paddingNotEos
        | .Err .Room => ∀ s, HuffmanDecodesTo (coded.val.map fun b => UInt8.ofNat b.val) s →
            room.val.length < s.length) ∧
      ∀ s, HuffmanDecodesTo (coded.val.map fun b => UInt8.ofNat b.val) s →
        s.length ≤ room.val.length →
        ∃ n, r.1 = .Ok n ∧ n.val = s.length ∧
          (r.2.val.take n.val).map (fun b => UInt8.ofNat b.val) = s := by
  obtain ⟨r, hr, hcase⟩ := decode_into_decodeWith coded room
  refine ⟨r, hr, ?_, ?_⟩
  · rcases hcase with hroom | ⟨n, w, h1, hn, h2, hd⟩ | ⟨e, h1, hd⟩
    · rw [hroom]
      intro s hs
      by_contra hle
      obtain ⟨r', hr', hne⟩ := decode_into_room coded room s
        ((decode_obligation _ s).mpr hs) (by omega)
      rw [hr, ok.injEq] at hr'
      subst hr'
      exact hne hroom
    · rw [h1]
      have hw : (r.2.val.take n.val) = w := by
        rw [h2, hn]; simp
      refine ⟨?_, ?_⟩
      · change HuffmanDecodesTo (octsOf coded.val) (octsOf (r.2.val.take n.val))
        rw [hw]
        exact (decode_obligation _ _).mp hd
      · rw [h2, hn]; simp
    · rw [h1]
      have := errorOf_applies _ e hd
      cases e <;> exact this
  · intro s hs hle
    change HuffmanDecodesTo (octsOf coded.val) s at hs
    change ∃ n, r.1 = .Ok n ∧ n.val = s.length ∧ octsOf (r.2.val.take n.val) = s
    obtain ⟨r', hr', hne⟩ := decode_into_room coded room s ((decode_obligation _ s).mpr hs) hle
    rw [hr, ok.injEq] at hr'
    subst hr'
    rcases hcase with hroom | ⟨n, w, h1, hn, h2, hd⟩ | ⟨e, h1, hd⟩
    · exact absurd hroom hne
    · have hd' := (decode_obligation _ s).mpr hs
      change decodeWith (octsOf coded.val) = .ok (octsOf w) at hd
      rw [hd'] at hd
      simp only [Except.ok.injEq] at hd
      have hlen : w.length = s.length := by rw [hd]; simp [octsOf]
      refine ⟨n, h1, by rw [hn, hlen], ?_⟩
      rw [h2, hn, hd]
      simp
    · have hd' := (decode_obligation _ s).mpr hs
      rw [hd'] at hd
      cases hd

/-- RFC 7541 Section 5.2, the decoded length. `decoded_len` gives the length
of the string the data decodes to, or the Section 5.2 error that applies. -/
theorem decoded_len_rfc (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧
      match r with
      | .Ok n => ∃ s, HuffmanDecodesTo (coded.val.map fun b => UInt8.ofNat b.val) s ∧
          n.val = s.length
      | .Err .Code => HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .eosSymbol
      | .Err .PaddingTooLong =>
          HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .paddingTooLong
      | .Err .PaddingNotEos =>
          HuffmanErrorApplies (coded.val.map fun b => UInt8.ofNat b.val) .paddingNotEos := by
  obtain ⟨r, hr, hcase⟩ := decoded_len_decodeWith coded hroom
  refine ⟨r, hr, ?_⟩
  rcases hcase with ⟨n, out, rfl, hn, hd⟩ | ⟨e, rfl, hd⟩
  · exact ⟨out, (decode_obligation _ out).mp hd, hn⟩
  · have := errorOf_applies _ e hd
    cases e <;> exact this

/-- The emitter, from `Encode::new`'s state, with four octets of room per
plain octet: it finishes, and its octets are the Section 5.2 bits. -/
theorem emit_target (plain out : Slice U8) (hroom : 4 * plain.val.length ≤ out.val.length) :
    ∃ w e' out', huffman.Encode.Insts.Fictionet_codecEmitEmit.emit ⟨plain, 0#u64, 0#u32⟩ out =
        ok ((w, true), e', out') ∧ outBits (out'.val.take w.val) = target (plainOf plain) := by
  let e0 : huffman.Encode := ⟨plain, 0#u64, 0#u32⟩
  have hc0 : Coded [] (plainOf plain) e0.rest e0.pending.val e0.bits.val := new_coded _
  obtain ⟨w, done, e', out', hem, hl, hw, hstate, hdone, hfill⟩ :=
    emit_spec [] rfl (plainOf plain) e0 out (Or.inl ⟨hc0, show (0#u32).val < 32 by decide⟩)
  have hpl : (plainOf plain).length = plain.val.length := by simp [plainOf]
  have hd : done = true := by
    by_contra hf
    have hf' : done = false := by simpa using hf
    have hwfull := hfill hf'
    have hnot := (not_congr hdone).1 (by simp [hf'])
    rcases hstate with ⟨hc, _⟩ | ⟨he, hn, _⟩
    · have hl1 := congrArg List.length hc
      simp only [List.nil_append, List.length_append, outBits, length_octetsBits,
        List.length_map, List.length_take, length_bitsOf] at hl1
      have hlen : out'.val.length = out.val.length := hl
      have hwv : w.val = out.val.length := hwfull
      have hmax := huffBits_length_le (plainOf plain)
      have hz : plain.val.length = 0 := by
        rw [hpl] at hmax
        have : min w.val out'.val.length = w.val := by omega
        omega
      have hn : e'.bits.val = 0 := by
        have : min w.val out'.val.length = w.val := by omega
        omega
      have hrbits : huffBits (plainOf e'.rest) = [] := by
        apply List.eq_nil_of_length_eq_zero
        have : min w.val out'.val.length = w.val := by omega
        omega
      have hr0 : e'.rest.length = 0 := by
        have hrnil := huffBits_eq_nil _ hrbits
        have hrl := congrArg List.length hrnil
        simpa only [plainOf, List.length_map, List.length_nil] using hrl
      exact hnot ⟨hr0, hn⟩
    · exact hnot ⟨he, hn⟩
  subst hd
  refine ⟨w, e', out', hem, ?_⟩
  have ha : (outBits (out'.val.take w.val)).length % 8 = 0 := by
    simp [outBits, length_octetsBits]
  obtain ⟨he, hn⟩ := hdone.1 rfl
  exact finished_target _ ha (plainOf plain) e' (by simpa only [List.nil_append] using hstate) he hn

/-- RFC 7541 Section 5.2 and Appendix B, encoding. `Encode::new` emitted
into four octets of room per plain octet finishes, and writes the one
encoding `HuffmanEncodes` allows: the codes of the octets, then the most
significant bits of EOS up to the octet boundary. -/
theorem encode_rfc (plain out : Slice U8) (hroom : 4 * plain.val.length ≤ out.val.length) :
    ∃ e, huffman.Encode.new plain = ok e ∧
    ∃ w e' out', huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, true), e', out') ∧
      HuffmanEncodes (plain.val.map fun b => UInt8.ofNat b.val)
        ((out'.val.take w.val).map fun b => UInt8.ofNat b.val) := by
  obtain ⟨w, e', out', hem, ht⟩ := emit_target plain out hroom
  exact ⟨_, encode_new_spec plain, w, e', out', hem, ht⟩

/-- `encoded_len` is the length of that encoding. -/
theorem encoded_len_rfc (plain : Slice U8) (hs : plain.val.length ≤ Usize.max / 4) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      ∃ out, HuffmanEncodes (plain.val.map fun b => UInt8.ofNat b.val) out ∧ n.val = out.length := by
  obtain ⟨n, hn, hnv⟩ := encoded_length_bounded plain hs
  refine ⟨n, hn, ?_⟩
  have h4 : 4 * plain.val.length ≤ Usize.max := by omega
  let room : Slice U8 := Slice.from (List.replicate (4 * plain.val.length) 0#u8) (by simpa using h4)
  obtain ⟨e, he, w, e', out', hem, henc⟩ := encode_rfc plain room (by simp [room])
  refine ⟨_, henc, ?_⟩
  have hb : octetsBits ((out'.val.take w.val).map oct) = target (plainOf plain) := henc
  have hl := congrArg List.length hb
  rw [length_octetsBits, target_length] at hl
  have hlp : lengthPlain plain = plainOf plain := rfl
  rw [hnv, hlp]
  change _ = ((out'.val.take w.val).map oct).length
  omega

theorem map_oct_inj : ∀ {a b : List U8}, a.map oct = b.map oct → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx : x = y := UScalar.val_eq_imp _ _ (by
      have := congrArg UInt8.toNat h.1
      rwa [oct_toNat, oct_toNat] at this)
    rw [hx, map_oct_inj h.2]

/-- The round trip. What the encoder writes for any plain octets, decoded by
`decode_into` into room for them, gives back the plain octets. -/
theorem roundtrip_rfc (plain out room : Slice U8) (hroom : 4 * plain.val.length ≤ out.val.length)
    (hfit : plain.val.length ≤ room.val.length) :
    ∃ e, huffman.Encode.new plain = ok e ∧
    ∃ w e' out', huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, true), e', out') ∧
      HuffmanEncodes (plain.val.map fun b => UInt8.ofNat b.val)
        ((out'.val.take w.val).map fun b => UInt8.ofNat b.val) ∧
      ∀ coded : Slice U8, coded.val = out'.val.take w.val →
        ∃ n room', huffman.decode_into coded room = ok (.Ok n, room') ∧
          room'.val.take n.val = plain.val := by
  obtain ⟨e, he, w, e', out', hem, henc⟩ := encode_rfc plain out hroom
  refine ⟨e, he, w, e', out', hem, henc, fun coded hc => ?_⟩
  have hdec : HuffmanDecodesTo (coded.val.map fun b => UInt8.ofNat b.val)
      (plain.val.map fun b => UInt8.ofNat b.val) := by
    rw [hc]; exact (huffmanDecodesTo_iff_encodes _ _).mpr henc
  obtain ⟨r, hr, -, hall⟩ := decode_into_rfc coded room
  obtain ⟨n, h1, -, h3⟩ := hall _ hdec (by simpa using hfit)
  refine ⟨n, r.2, ?_, map_oct_inj h3⟩
  rw [hr]
  rcases r with ⟨r1, r2⟩
  simp only at h1
  rw [h1]

end HuffmanRefines
