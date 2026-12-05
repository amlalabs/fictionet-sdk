import CryptoSpec.KeyAgreement

section

namespace Tls

/-! ## §3 Presentation language -/

/- RFC text (verbatim):
RFC 8446 3.1:
  The representation of all data items is explicitly specified.  The
  basic data block size is one byte (i.e., 8 bits).  Multiple-byte data
  items are concatenations of bytes, from left to right, from top to
  bottom.  From the byte stream, a multi-byte item (a numeric in the
  following example) is formed (using C notation) by:

     value = (byte[0] << 8*(n-1)) | (byte[1] << 8*(n-2)) |
             ... | byte[n-1];

  This byte ordering for multi-byte values is the commonplace network
  byte order or big-endian format.
-/
/-- §3.1: the basic data block is one byte. -/
abbrev Bytes := List UInt8

/- RFC text (verbatim):
RFC 8446 3.1:
  The representation of all data items is explicitly specified.  The
  basic data block size is one byte (i.e., 8 bits).  Multiple-byte data
  items are concatenations of bytes, from left to right, from top to
  bottom.  From the byte stream, a multi-byte item (a numeric in the
  following example) is formed (using C notation) by:

     value = (byte[0] << 8*(n-1)) | (byte[1] << 8*(n-2)) |
             ... | byte[n-1];

  This byte ordering for multi-byte values is the commonplace network
  byte order or big-endian format.

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- §3.1, §3.3: an unsigned number of `w` bytes in network byte order. The
value is reduced modulo 2^(8w); every caller keeps it in range. -/
def be (w n : Nat) : Bytes :=
  (List.range w).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/- RFC text (verbatim):
RFC 8446 3.1:
  The representation of all data items is explicitly specified.  The
  basic data block size is one byte (i.e., 8 bits).  Multiple-byte data
  items are concatenations of bytes, from left to right, from top to
  bottom.  From the byte stream, a multi-byte item (a numeric in the
  following example) is formed (using C notation) by:

     value = (byte[0] << 8*(n-1)) | (byte[1] << 8*(n-2)) |
             ... | byte[n-1];

  This byte ordering for multi-byte values is the commonplace network
  byte order or big-endian format.

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- §3.3: the value of a big-endian byte string. -/
def beNat (b : Bytes) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.3:
  uint8 uint16[2];
  uint8 uint24[3];
  uint8 uint32[4];
  uint8 uint64[8];
-/
/-- §3.3 `uint8`. -/
def u8 (x : UInt8) : Bytes := [x]
/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.3:
  uint8 uint16[2];
  uint8 uint24[3];
  uint8 uint32[4];
  uint8 uint64[8];

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- §3.3 `uint16`. -/
def u16 (x : UInt16) : Bytes := be 2 x.toNat
/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.3:
  uint8 uint16[2];
  uint8 uint24[3];
  uint8 uint32[4];
  uint8 uint64[8];

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- §3.3 `uint32`. -/
def u32 (x : UInt32) : Bytes := be 4 x.toNat

/- RFC text (verbatim):
RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.

RFC 8446 3.4:
  In the following example, "mandatory" is a vector that must contain
  between 300 and 400 bytes of type opaque.  It can never be empty.
  The actual length field consumes two bytes, a uint16, which is
  sufficient to represent the value 400 (see Section 3.3).  Similarly,
  "longer" can represent up to 800 bytes of data, or 400 uint16
  elements, and it may be empty.  Its encoding will include a two-byte
  actual length field prepended to the vector.  The length of an
  encoded vector must be an exact multiple of the length of a single
  element (e.g., a 17-byte vector of uint16 would be illegal).
-/
/-- §3.4: the length field of a variable-length vector takes "as many bytes
as required to hold the vector's specified maximum (ceiling) length". -/
def lenWidth (ceiling : Nat) : Nat :=
  if ceiling < 2 ^ 8 then 1
  else if ceiling < 2 ^ 16 then 2
  else if ceiling < 2 ^ 24 then 3
  else 4

/- RFC text (verbatim):
RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.
-/
/-- §3.4: the legal range `<floor..ceiling>` of a variable-length vector,
counted in bytes. -/
structure Bound where
  floor : Nat
  ceiling : Nat

/- RFC text (verbatim):
RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.

RFC 8446 3.4:
  In the following example, "mandatory" is a vector that must contain
  between 300 and 400 bytes of type opaque.  It can never be empty.
  The actual length field consumes two bytes, a uint16, which is
  sufficient to represent the value 400 (see Section 3.3).  Similarly,
  "longer" can represent up to 800 bytes of data, or 400 uint16
  elements, and it may be empty.  Its encoding will include a two-byte
  actual length field prepended to the vector.  The length of an
  encoded vector must be an exact multiple of the length of a single
  element (e.g., a 17-byte vector of uint16 would be illegal).
-/
/-- §3.4: the actual length must lie in the declared range. -/
def Bound.Holds (r : Bound) (body : Bytes) : Prop :=
  r.floor ≤ body.length ∧ body.length ≤ r.ceiling

/- RFC text (verbatim):
RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.

RFC 8446 3.4:
  In the following example, "mandatory" is a vector that must contain
  between 300 and 400 bytes of type opaque.  It can never be empty.
  The actual length field consumes two bytes, a uint16, which is
  sufficient to represent the value 400 (see Section 3.3).  Similarly,
  "longer" can represent up to 800 bytes of data, or 400 uint16
  elements, and it may be empty.  Its encoding will include a two-byte
  actual length field prepended to the vector.  The length of an
  encoded vector must be an exact multiple of the length of a single
  element (e.g., a 17-byte vector of uint16 would be illegal).
-/
/-- §3.4: "the actual length precedes the vector's contents in the byte
stream". The element encoding is concatenated by the caller, so the length
is always a whole number of elements. -/
def vec (r : Bound) (body : Bytes) : Bytes :=
  be (lenWidth r.ceiling) body.length ++ body

/- No RFC rule: this spec's encoder-and-range form of a presentation-language type (module header, Syntax); the rules are in each grammar -/
/-- A grammar: an encoder and the range conditions of its fields. -/
structure Grammar (α : Type) where
  enc : α → Bytes
  syn : α → Prop

/- No RFC rule: the meaning of a valid byte string in this spec's grammar form (module header, Syntax) -/
/-- `b` is a valid encoding of `v`: the meaning of a valid byte string. -/
def Grammar.Parses {α : Type} (g : Grammar α) (b : Bytes) (v : α) : Prop :=
  g.syn v ∧ g.enc v = b

/- No RFC rule: a valid byte string of a grammar, defined from Grammar.Parses -/
/-- `b` is a valid byte string of the grammar. -/
def Grammar.Valid {α : Type} (g : Grammar α) (b : Bytes) : Prop :=
  ∃ v, g.Parses b v

/- RFC text (verbatim):
RFC 8446 3.2:
  Single-byte entities containing uninterpreted data are of
  type opaque.

RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.
-/
/-- A vector of opaque bytes `opaque x<floor..ceiling>`. -/
def opaqueVec (r : Bound) : Grammar Bytes where
  enc := vec r
  syn := r.Holds

/- RFC text (verbatim):
RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.

RFC 8446 3.4:
  In the following example, "mandatory" is a vector that must contain
  between 300 and 400 bytes of type opaque.  It can never be empty.
  The actual length field consumes two bytes, a uint16, which is
  sufficient to represent the value 400 (see Section 3.3).  Similarly,
  "longer" can represent up to 800 bytes of data, or 400 uint16
  elements, and it may be empty.  Its encoding will include a two-byte
  actual length field prepended to the vector.  The length of an
  encoded vector must be an exact multiple of the length of a single
  element (e.g., a 17-byte vector of uint16 would be illegal).
-/
/-- A vector of `uint16` values `uint16 x<floor..ceiling>`. -/
def u16Vec (r : Bound) : Grammar (List UInt16) where
  enc xs := vec r (xs.flatMap u16)
  syn xs := r.Holds (xs.flatMap u16)

/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.
-/
/-- A vector of `uint8` values. -/
def u8Vec (r : Bound) : Grammar (List UInt8) where
  enc xs := vec r xs
  syn xs := r.Holds xs

/- RFC text (verbatim):
RFC 8446 3.4:
  A vector (single-dimensioned array) is a stream of homogeneous data
  elements.  The size of the vector may be specified at documentation
  time or left unspecified until runtime.  In either case, the length
  declares the number of bytes, not the number of elements, in the
  vector.  The syntax for specifying a new type, T', that is a fixed-
  length vector of type T is

     T T'[n];

  Here, T' occupies n bytes in the data stream, where n is a multiple
  of the size of T.  The length of the vector is not included in the
  encoded stream.

RFC 8446 3.4:
  Variable-length vectors are defined by specifying a subrange of legal
  lengths, inclusively, using the notation <floor..ceiling>.  When
  these are encoded, the actual length precedes the vector's contents
  in the byte stream.  The length will be in the form of a number
  consuming as many bytes as required to hold the vector's specified
  maximum (ceiling) length.  A variable-length vector with an actual
  length field of zero is referred to as an empty vector.

RFC 8446 3.6:
  Fixed- and variable-length vector fields are allowed using the
  standard vector syntax.  Structures V1 and V2 in the variants example
  (Section 3.8) demonstrate this.
-/
/-- A vector of structures, each with its own grammar. -/
def listVec {α : Type} (r : Bound) (g : Grammar α) : Grammar (List α) where
  enc xs := vec r (xs.flatMap g.enc)
  syn xs := (∀ x ∈ xs, g.syn x) ∧ r.Holds (xs.flatMap g.enc)

/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.3:
  uint8 uint16[2];
  uint8 uint24[3];
  uint8 uint32[4];
  uint8 uint64[8];

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- A single `uint16`. -/
def u16G : Grammar UInt16 where
  enc := u16
  syn _ := True

/- RFC text (verbatim):
RFC 8446 3.3:
  The basic numeric data type is an unsigned byte (uint8).  All larger
  numeric data types are constructed from a fixed-length series of
  bytes concatenated as described in Section 3.1 and are also unsigned.
  The following numeric types are predefined.

RFC 8446 3.3:
  uint8 uint16[2];
  uint8 uint24[3];
  uint8 uint32[4];
  uint8 uint64[8];

RFC 8446 3.3:
  All values, here and elsewhere in the specification, are transmitted
  in network byte (big-endian) order; the uint32 represented by the hex
  bytes 01 02 03 04 is equivalent to the decimal value 16909060.
-/
/-- A single `uint32`. -/
def u32G : Grammar UInt32 where
  enc := u32
  syn _ := True

/- No RFC rule: the encoding of `struct {}`, a structure with no fields and so no bytes; its users (§4.2.6, §4.2.10, §4.5) carry their RFC text -/
/-- `struct {}`: the empty structure, encoded as no bytes. -/
def emptyG : Grammar Unit where
  enc _ := []
  syn _ := True

/- No RFC rule: an uninterpreted remainder of bytes, a grammar helper with no rule of its own -/
/-- An unstructured remainder: any bytes. -/
def anyG : Grammar Bytes where
  enc b := b
  syn _ := True

end Tls
end
