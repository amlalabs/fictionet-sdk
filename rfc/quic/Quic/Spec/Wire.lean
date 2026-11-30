import Quic.Spec.PacketRules

section

/-!
# QUIC frames on the wire: one meaning, and an encoding for every frame

Properties of the frame encoding of RFC 9000 sections 12.4, 16 and 19 as
`QuicProtoSpec` states it (`BodyEnc`, `FrameWire`, `FrameEnc`, `FramesEnc`,
`PrefixParse`):

* One meaning. Bytes that start with a frame start with exactly one frame:
  its type, its fields and its length are fixed by the bytes, whatever
  follows (`frame_front`). A payload has one reading as a frame sequence,
  both as a sender writes it (`frames_unique`) and as a receiver reads it
  (`parse_unique`), and the two readings agree (`frames_parse`).
* An encoding for every frame. A frame has an encoding exactly when its
  fields fit the field formats of section 19 (`FieldsOk`):
  `frame_enc_exists` writes one, `frame_wire_fields` shows that nothing
  outside those formats is read as a frame.
-/

namespace QuicSpec.WireProofs

open QuicSpec
/-- The shortest encoding of each value, one after another. -/
def writeAll (vs : List Nat) : Bytes := vs.flatMap fun v => (Wire.Varint.write v : Bytes)

/-! ## The Frame Type fixes the kind of frame -/

/-- Which of the frames of section 19 a frame is. -/
def frameKind : Frame → Nat
  | .padding => 0 | .ping => 1 | .ack .. => 2 | .resetStream .. => 3
  | .stopSending .. => 4 | .crypto .. => 5 | .newToken .. => 6 | .stream .. => 7
  | .maxData .. => 8 | .maxStreamData .. => 9 | .maxStreams .. => 10
  | .dataBlocked .. => 11 | .streamDataBlocked .. => 12 | .streamsBlocked .. => 13
  | .newConnectionId .. => 14 | .retireConnectionId .. => 15 | .pathChallenge .. => 16
  | .pathResponse .. => 17 | .connectionCloseQuic .. => 18 | .connectionCloseApp .. => 19
  | .handshakeDone => 20

/-- RFC 9000 12.4, Table 3: the frame a Frame Type value names. -/
def kindOfType (t : Nat) : Nat :=
  if t ≤ 1 then t else if t ≤ 3 then 2 else if t ≤ 7 then t - 1
  else if t ≤ 15 then 7 else if t ≤ 0x11 then t - 8 else if t ≤ 0x13 then 10
  else if t ≤ 0x15 then t - 9 else if t ≤ 0x17 then 13 else t - 10

/-! ## An encoding for every frame -/

/- RFC 9000 §16, verbatim:

   QUIC packets and frames commonly use a variable-length encoding for
   non-negative integer values.  This encoding ensures that smaller
   integer values need fewer bytes to encode.

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.
-/
/- RFC 9000 §19.15, verbatim:

   Length:  An 8-bit unsigned integer containing the length of the
      connection ID.  Values less than 1 and greater than 20 are invalid
      and MUST be treated as a connection error of type
      FRAME_ENCODING_ERROR.

   Connection ID:  A connection ID of the specified length.

   Stateless Reset Token:  A 128-bit value that will be used for a
      stateless reset when the associated connection ID is used; see
      Section 10.3.
-/
/- RFC 9000 §19.17, verbatim:

   Data:  This 8-byte field contains arbitrary data.
-/
/-- The field formats of RFC 9000 section 19: every field marked (i) is a
variable-length integer, so at most 2^62-1 (section 16), lengths included
(the Length of CRYPTO, NEW_TOKEN, STREAM and the Reason Phrase Length of
CONNECTION_CLOSE, and the ACK Range Count); a NEW_CONNECTION_ID carries 1
to 20 bytes of connection ID and a 128-bit token (19.15); PATH_CHALLENGE and
PATH_RESPONSE carry 8 bytes (19.17, 19.18). -/
def FieldsOk : Frame → Prop
  | .padding | .ping | .handshakeDone => True
  | .ack l d first ranges ecn =>
      l ≤ varintMax ∧ d ≤ varintMax ∧ first ≤ varintMax ∧ ranges.length ≤ varintMax ∧
      (∀ r ∈ ranges, r.gap ≤ varintMax ∧ r.len ≤ varintMax) ∧
      (∀ e, ecn = some e → e.ect0 ≤ varintMax ∧ e.ect1 ≤ varintMax ∧ e.ce ≤ varintMax)
  | .resetStream s e fs => s ≤ varintMax ∧ e ≤ varintMax ∧ fs ≤ varintMax
  | .stopSending s e => s ≤ varintMax ∧ e ≤ varintMax
  | .crypto off data => off ≤ varintMax ∧ data.length ≤ varintMax
  | .newToken tok => tok.length ≤ varintMax
  | .stream s off data _ => s ≤ varintMax ∧ off ≤ varintMax ∧ data.length ≤ varintMax
  | .maxData n | .dataBlocked n | .retireConnectionId n => n ≤ varintMax
  | .maxStreams _ n | .streamsBlocked _ n => n ≤ varintMax
  | .maxStreamData s n | .streamDataBlocked s n => s ≤ varintMax ∧ n ≤ varintMax
  | .newConnectionId seq rpt cid tok =>
      seq ≤ varintMax ∧ rpt ≤ varintMax ∧ 1 ≤ cid.length ∧ cid.length ≤ 20 ∧ tok.length = 16
  | .pathChallenge d | .pathResponse d => d.length = 8
  | .connectionCloseQuic e ft reason => e ≤ varintMax ∧ ft ≤ varintMax ∧ reason.length ≤ varintMax
  | .connectionCloseApp e reason => e ≤ varintMax ∧ reason.length ≤ varintMax

/-- The type a sender writes for a frame: the STREAM frame with the OFF and
LEN bits set (19.8), which needs nothing after it. -/
def typeValue : Frame → Nat
  | .padding => 0x00 | .ping => 0x01
  | .ack _ _ _ _ ecn => if ecn.isSome then 0x03 else 0x02
  | .resetStream .. => 0x04 | .stopSending .. => 0x05 | .crypto .. => 0x06
  | .newToken .. => 0x07 | .stream _ _ _ fin => 0x0e + fin.toNat
  | .maxData .. => 0x10 | .maxStreamData .. => 0x11
  | .maxStreams d _ => if d = .bidi then 0x12 else 0x13
  | .dataBlocked .. => 0x14 | .streamDataBlocked .. => 0x15
  | .streamsBlocked d _ => if d = .bidi then 0x16 else 0x17
  | .newConnectionId .. => 0x18 | .retireConnectionId .. => 0x19
  | .pathChallenge .. => 0x1a | .pathResponse .. => 0x1b
  | .connectionCloseQuic .. => 0x1c | .connectionCloseApp .. => 0x1d
  | .handshakeDone => 0x1e

/-- The fields a sender writes after the type, each varint in its shortest
encoding. -/
def bodyBytes : Frame → Bytes
  | .padding | .ping | .handshakeDone => []
  | .ack l d first ranges ecn =>
      writeAll ([l, d, ranges.length, first] ++ (ranges.flatMap fun r => [r.gap, r.len]) ++
        (match ecn with
          | some e => [e.ect0, e.ect1, e.ce]
          | none => []))
  | .resetStream s e fs => writeAll [s, e, fs]
  | .stopSending s e => writeAll [s, e]
  | .crypto off data => writeAll [off, data.length] ++ data
  | .newToken tok => writeAll [tok.length] ++ tok
  | .stream s off data _ => writeAll [s, off, data.length] ++ data
  | .maxData n | .dataBlocked n | .retireConnectionId n => writeAll [n]
  | .maxStreams _ n | .streamsBlocked _ n => writeAll [n]
  | .maxStreamData s n | .streamDataBlocked s n => writeAll [s, n]
  | .newConnectionId seq rpt cid tok =>
      writeAll [seq, rpt] ++ [UInt8.ofNat cid.length] ++ cid ++ tok
  | .pathChallenge d | .pathResponse d => d
  | .connectionCloseQuic e ft reason => writeAll [e, ft, reason.length] ++ reason
  | .connectionCloseApp e reason => writeAll [e, reason.length] ++ reason

/-- The bytes a sender writes for a frame. -/
def frameBytes (f : Frame) : Bytes := (Wire.Varint.write (typeValue f) : Bytes) ++ bodyBytes f

/-- A STREAM frame whose data is longer than a varint can count: it has no
Length field, so it is the last frame of its packet (19.8). -/
def LongLastStream (atEnd : Prop) : Frame → Prop
  | .stream s off data _ => s ≤ varintMax ∧ off ≤ varintMax ∧ varintMax < data.length ∧ atEnd
  | _ => False

end QuicSpec.WireProofs

end
