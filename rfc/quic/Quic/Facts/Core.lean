import Quic.Spec.Core
import SerialArithmetic
import WirePrelude
import WireVarint

section

namespace QuicSpec
/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
/-- Section 16: a varint is never empty. -/
theorem varint_nonempty {v : Nat} {bs : Bytes} (h : VarintEnc v bs) : 0 < bs.length := by
  obtain ⟨k, length, _, _⟩ := h
  rw [length]
  exact Nat.two_pow_pos k.val

/- RFC 9000 §16, verbatim:

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.
-/
/-- Section 16: a varint at the front of a byte string reads back as its
value, whatever follows it. Two encodings at the front of the same bytes are
the same encoding of the same value. -/
theorem varint_front {v v' : Nat} {b b' r r' : Bytes} (h : VarintEnc v b) (h' : VarintEnc v' b')
    (same : b ++ r = b' ++ r') : v = v' ∧ b = b' ∧ r = r' := by
  have d := Wire.Varint.encodes_decode h r
  rw [same, Wire.Varint.encodes_decode h' r'] at d
  obtain ⟨values, rests⟩ := Prod.mk.inj (Option.some.inj d)
  subst values rests
  exact ⟨rfl, List.append_cancel_right same, rfl⟩

/- RFC 9000 §18.2, verbatim:

   Many transport parameters listed here have integer values.  Those
   transport parameters that are identified as integers use a variable-
   length integer encoding; see Section 16.  Transport parameters have a
   default value of 0 if the transport parameter is absent, unless
   otherwise stated.
-/
/-- Section 18.2: an integer value has one meaning. -/
theorem integer_value_unique {v v' : Nat} {value : Bytes} (h : IntegerValue v value)
    (h' : IntegerValue v' value) : v = v' :=
  (varint_front (r := []) (r' := []) h h' rfl).1

/- RFC 9000 §18, verbatim:

   Transport Parameter {
     Transport Parameter ID (i),
     Transport Parameter Length (i),
     Transport Parameter Value (..),
   }

                  Figure 21: Transport Parameter Encoding

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.

   QUIC encodes transport parameters into a sequence of bytes, which is
   then included in the cryptographic handshake.
-/
/-- Section 18: a parameter is never empty (its identifier is a varint). -/
theorem parameter_nonempty {id : Nat} {value b : Bytes} (h : TransportParameterEnc id value b) :
    0 < b.length := by
  obtain ⟨hd, enc, rfl⟩ := h
  cases enc with
  | cons first _ =>
    have := varint_nonempty first
    simp only [List.length_append]
    omega

/- RFC 9000 §18, verbatim:

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.
-/
/-- Section 18, Figure 21: the identifier and the Length field at the front
fix the parameter, and with it the bytes that follow. -/
theorem parameter_front {id id' : Nat} {value value' b b' r r' : Bytes}
    (h : TransportParameterEnc id value b) (h' : TransportParameterEnc id' value' b')
    (same : b ++ r = b' ++ r') : id = id' ∧ value = value' ∧ r = r' := by
  obtain ⟨hd, enc, rfl⟩ := h
  obtain ⟨hd', enc', rfl⟩ := h'
  cases enc with
  | cons first rest =>
    cases rest with
    | cons length done =>
      cases done
      cases enc' with
      | cons first' rest' =>
        cases rest' with
        | cons length' done' =>
          cases done'
          simp only [List.append_nil, List.append_assoc] at same
          obtain ⟨ids, -, afterId⟩ := varint_front first first' same
          obtain ⟨lengths, -, afterLength⟩ := varint_front length length' afterId
          obtain ⟨values, rests⟩ := List.append_inj afterLength lengths
          exact ⟨ids, values, rests⟩

/- RFC 9000 §18, verbatim:

   The extension_data field of the quic_transport_parameters extension
   defined in [QUIC-TLS] contains the QUIC transport parameters.  They
   are encoded as a sequence of transport parameters, as shown in
   Figure 20:

   Transport Parameters {
     Transport Parameter (..) ...,
   }

                Figure 20: Sequence of Transport Parameters

   Each transport parameter is encoded as an (identifier, length, value)
   tuple, as shown in Figure 21:

   Transport Parameter {
     Transport Parameter ID (i),
     Transport Parameter Length (i),
     Transport Parameter Value (..),
   }

                  Figure 21: Transport Parameter Encoding

   The Transport Parameter Length field contains the length of the
   Transport Parameter Value field in bytes.

   QUIC encodes transport parameters into a sequence of bytes, which is
   then included in the cryptographic handshake.
-/
/-- Section 18, Figures 20 and 21: the extension_data of
quic_transport_parameters has one reading as a parameter sequence. -/
theorem transport_parameters_unique {ps qs : List (Nat × Bytes)} {bs : Bytes}
    (h : TransportParametersEnc ps bs) (h' : TransportParametersEnc qs bs) : ps = qs := by
  induction h generalizing qs with
  | nil =>
    generalize e : ([] : Bytes) = x at h'
    cases h' with
    | nil => rfl
    | cons first _ =>
      have := congrArg List.length e
      have := parameter_nonempty first
      simp only [List.length_nil, List.length_append] at *
      omega
  | @cons _ _ b _ bs0 first _ ih =>
    generalize e : b ++ bs0 = x at h'
    cases h' with
    | nil =>
      have := congrArg List.length e
      have := parameter_nonempty first
      simp only [List.length_nil, List.length_append] at *
      omega
    | cons first' rest' =>
      obtain ⟨rfl, rfl, rests⟩ := parameter_front first first' e
      subst rests
      rw [ih rest']

end QuicSpec

end
