import Quic.Spec.Core.Base

section

namespace QuicSpec

/-! ## Frames (RFC 9000 section 19): the decoded meaning -/

/- RFC 9000 §12.4, verbatim:

   Table 3 lists and summarizes information about each frame type that
   is defined in this specification.  A description of this summary is
   included after the table.

    +============+======================+===============+======+======+
    | Type Value | Frame Type Name      | Definition    | Pkts | Spec |
    +============+======================+===============+======+======+
    | 0x00       | PADDING              | Section 19.1  | IH01 | NP   |
    +------------+----------------------+---------------+------+------+
    | 0x01       | PING                 | Section 19.2  | IH01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x02-0x03  | ACK                  | Section 19.3  | IH_1 | NC   |
    +------------+----------------------+---------------+------+------+
    | 0x04       | RESET_STREAM         | Section 19.4  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x05       | STOP_SENDING         | Section 19.5  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x06       | CRYPTO               | Section 19.6  | IH_1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x07       | NEW_TOKEN            | Section 19.7  | ___1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x08-0x0f  | STREAM               | Section 19.8  | __01 | F    |
    +------------+----------------------+---------------+------+------+
    | 0x10       | MAX_DATA             | Section 19.9  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x11       | MAX_STREAM_DATA      | Section 19.10 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x12-0x13  | MAX_STREAMS          | Section 19.11 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x14       | DATA_BLOCKED         | Section 19.12 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x15       | STREAM_DATA_BLOCKED  | Section 19.13 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x16-0x17  | STREAMS_BLOCKED      | Section 19.14 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x18       | NEW_CONNECTION_ID    | Section 19.15 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x19       | RETIRE_CONNECTION_ID | Section 19.16 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x1a       | PATH_CHALLENGE       | Section 19.17 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1b       | PATH_RESPONSE        | Section 19.18 | ___1 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1c-0x1d  | CONNECTION_CLOSE     | Section 19.19 | ih01 | N    |
    +------------+----------------------+---------------+------+------+
    | 0x1e       | HANDSHAKE_DONE       | Section 19.20 | ___1 |      |
    +------------+----------------------+---------------+------+------+

                            Table 3: Frame Types
-/
/-- The meaning of each frame. Encoding choices (varint lengths, the OFF and
LEN bits of STREAM) are not part of the meaning; the STREAM offset is 0
when the Offset field is absent (19.8). -/
inductive Frame
  /-- 19.1, type 0x00. -/
  | padding
  /-- 19.2, type 0x01. -/
  | ping
  /-- 19.3, types 0x02 (no ECN) and 0x03 (ECN counts present). -/
  | ack (largest ackDelay firstRange : Nat) (ranges : List AckRange) (ecn : Option EcnCounts)
  /-- 19.4, type 0x04. -/
  | resetStream (streamId appError finalSize : Nat)
  /-- 19.5, type 0x05. -/
  | stopSending (streamId appError : Nat)
  /-- 19.6, type 0x06. -/
  | crypto (offset : Nat) (data : Bytes)
  /-- 19.7, type 0x07. -/
  | newToken (token : Bytes)
  /-- 19.8, types 0x08..0x0f. -/
  | stream (streamId offset : Nat) (data : Bytes) (fin : Bool)
  /-- 19.9, type 0x10. -/
  | maxData (maximum : Nat)
  /-- 19.10, type 0x11. -/
  | maxStreamData (streamId maximum : Nat)
  /-- 19.11, types 0x12 (bidirectional) and 0x13 (unidirectional). -/
  | maxStreams (dir : Dir) (maximum : Nat)
  /-- 19.12, type 0x14. -/
  | dataBlocked (maximum : Nat)
  /-- 19.13, type 0x15. -/
  | streamDataBlocked (streamId maximum : Nat)
  /-- 19.14, types 0x16 (bidirectional) and 0x17 (unidirectional). -/
  | streamsBlocked (dir : Dir) (maximum : Nat)
  /-- 19.15, type 0x18. -/
  | newConnectionId (seq retirePriorTo : Nat) (cid : Bytes) (resetToken : Bytes)
  /-- 19.16, type 0x19. -/
  | retireConnectionId (seq : Nat)
  /-- 19.17, type 0x1a. -/
  | pathChallenge (data : Bytes)
  /-- 19.18, type 0x1b. -/
  | pathResponse (data : Bytes)
  /-- 19.19, type 0x1c: QUIC-layer close, with the triggering frame type. -/
  | connectionCloseQuic (errorCode frameType : Nat) (reason : Bytes)
  /-- 19.19, type 0x1d: application close. -/
  | connectionCloseApp (errorCode : Nat) (reason : Bytes)
  /-- 19.20, type 0x1e. -/
  | handshakeDone
  deriving DecidableEq, Repr

/- RFC 9000 §12.4, verbatim:

    +============+======================+===============+======+======+
    | Type Value | Frame Type Name      | Definition    | Pkts | Spec |
    +============+======================+===============+======+======+
    | 0x00       | PADDING              | Section 19.1  | IH01 | NP   |
    +------------+----------------------+---------------+------+------+
    | 0x01       | PING                 | Section 19.2  | IH01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x02-0x03  | ACK                  | Section 19.3  | IH_1 | NC   |
    +------------+----------------------+---------------+------+------+
    | 0x04       | RESET_STREAM         | Section 19.4  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x05       | STOP_SENDING         | Section 19.5  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x06       | CRYPTO               | Section 19.6  | IH_1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x07       | NEW_TOKEN            | Section 19.7  | ___1 |      |
    +------------+----------------------+---------------+------+------+
    | 0x08-0x0f  | STREAM               | Section 19.8  | __01 | F    |
    +------------+----------------------+---------------+------+------+
    | 0x10       | MAX_DATA             | Section 19.9  | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x11       | MAX_STREAM_DATA      | Section 19.10 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x12-0x13  | MAX_STREAMS          | Section 19.11 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x14       | DATA_BLOCKED         | Section 19.12 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x15       | STREAM_DATA_BLOCKED  | Section 19.13 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x16-0x17  | STREAMS_BLOCKED      | Section 19.14 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x18       | NEW_CONNECTION_ID    | Section 19.15 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x19       | RETIRE_CONNECTION_ID | Section 19.16 | __01 |      |
    +------------+----------------------+---------------+------+------+
    | 0x1a       | PATH_CHALLENGE       | Section 19.17 | __01 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1b       | PATH_RESPONSE        | Section 19.18 | ___1 | P    |
    +------------+----------------------+---------------+------+------+
    | 0x1c-0x1d  | CONNECTION_CLOSE     | Section 19.19 | ih01 | N    |
    +------------+----------------------+---------------+------+------+
    | 0x1e       | HANDSHAKE_DONE       | Section 19.20 | ___1 |      |
    +------------+----------------------+---------------+------+------+

                            Table 3: Frame Types

   The "Pkts" column in Table 3 lists the types of packets that each
   frame type could appear in, indicated by the following characters:

   I:   Initial (Section 17.2.2)

   H:   Handshake (Section 17.2.4)

   0:   0-RTT (Section 17.2.3)

   1:   1-RTT (Section 17.3.1)
   ih:  Only a CONNECTION_CLOSE frame of type 0x1c can appear in Initial
        or Handshake packets.

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
/-- 12.4 Table 3, "Pkts" column: the packet types each frame may appear in.
"ih" for CONNECTION_CLOSE: only type 0x1c in Initial and Handshake. -/
def Frame.pkts : Frame → List PacketType
  | .padding | .ping => [.initial, .handshake, .zeroRtt, .oneRtt]
  | .ack .. => [.initial, .handshake, .oneRtt]
  | .resetStream .. | .stopSending .. => [.zeroRtt, .oneRtt]
  | .crypto .. => [.initial, .handshake, .oneRtt]
  | .newToken .. => [.oneRtt]
  | .stream .. => [.zeroRtt, .oneRtt]
  | .maxData .. | .maxStreamData .. | .maxStreams .. | .dataBlocked ..
  | .streamDataBlocked .. | .streamsBlocked .. | .newConnectionId ..
  | .retireConnectionId .. | .pathChallenge .. => [.zeroRtt, .oneRtt]
  | .pathResponse .. => [.oneRtt]
  | .connectionCloseQuic .. => [.initial, .handshake, .zeroRtt, .oneRtt]
  | .connectionCloseApp .. => [.zeroRtt, .oneRtt]
  | .handshakeDone => [.oneRtt]

/- RFC 9000 §12.4, verbatim:

   For more details about these restrictions, see Section 12.5.  Note
   that all frames can appear in 1-RTT packets.  An endpoint MUST treat
   receipt of a frame in a packet type that is not permitted as a
   connection error of type PROTOCOL_VIOLATION.
-/
def Frame.PermittedIn (f : Frame) (pt : PacketType) : Prop := pt ∈ f.pkts

/- RFC 9000 §12.4, verbatim:

   The "Spec" column in Table 3 summarizes any special rules governing
   the processing or generation of the frame type, as indicated by the
   following characters:

   N:   Packets containing only frames with this marking are not ack-
        eliciting; see Section 13.2.
-/
/- RFC 9000 §13.2, verbatim:

   Endpoints acknowledge all packets they receive and process.  However,
   only ack-eliciting packets cause an ACK frame to be sent within the
   maximum ack delay.  Packets that are not ack-eliciting are only
   acknowledged when an ACK frame is sent for other reasons.

   In general, frequent feedback from a receiver improves loss and
   congestion response, but this has to be balanced against excessive
   load generated by a receiver that sends an ACK frame in response to
   every ack-eliciting packet.  The guidance offered below seeks to
   strike this balance.
-/
/-- 12.4 "Spec" column N: PADDING, ACK and CONNECTION_CLOSE are not
ack-eliciting; every other frame is (RFC 9000 13.2, referenced by 12.4). -/
def Frame.AckEliciting : Frame → Prop
  | .padding | .ack .. | .connectionCloseQuic .. | .connectionCloseApp .. => False
  | _ => True

/-- The stream a stream-bearing frame refers to. -/
def Frame.streamId? : Frame → Option Nat
  | .resetStream s .. | .stopSending s .. | .stream s .. | .maxStreamData s ..
  | .streamDataBlocked s .. => some s
  | _ => none

/- RFC 9000 §19.3.1, verbatim:

   Each ACK Range consists of alternating Gap and ACK Range Length
   values in descending packet number order.  ACK Ranges can be
   repeated.  The number of Gap and ACK Range Length values is
   determined by the ACK Range Count field; one of each value is present
   for each value in the ACK Range Count field.

   ACK Ranges are structured as shown in Figure 26.

   ACK Range {
     Gap (i),
     ACK Range Length (i),
   }

                           Figure 26: ACK Ranges

   The fields that form each ACK Range are:

   Gap:  A variable-length integer indicating the number of contiguous
      unacknowledged packets preceding the packet number one lower than
      the smallest in the preceding ACK Range.

   ACK Range Length:  A variable-length integer indicating the number of
      contiguous acknowledged packets preceding the largest packet
      number, as determined by the preceding Gap.

   Gap and ACK Range Length values use a relative integer encoding for
   efficiency.  Though each encoded value is positive, the values are
   subtracted, so that each ACK Range describes progressively lower-
   numbered packets.

   Each ACK Range acknowledges a contiguous range of packets by
   indicating the number of acknowledged packets that precede the
   largest packet number in that range.  A value of 0 indicates that
   only the largest packet number is acknowledged.  Larger ACK Range
   values indicate a larger range, with corresponding lower values for
   the smallest packet number in the range.  Thus, given a largest
   packet number for the range, the smallest value is determined by the
   following formula:

      smallest = largest - ack_range

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.

   The largest value for an ACK Range is determined by cumulatively
   subtracting the size of all preceding ACK Range Lengths and Gaps.

   Each Gap indicates a range of packets that are not being
   acknowledged.  The number of packets in the gap is one higher than
   the encoded value of the Gap field.

   The value of the Gap field establishes the largest packet number
   value for the subsequent ACK Range using the following formula:

      largest = previous_smallest - gap - 2

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
/-- 19.3.1: the acknowledged ranges as (smallest, largest) pairs, computed in
the integers so that a negative packet number is visible. After the first
range, `largest = previous_smallest - gap - 2` and
`smallest = largest - ack_range`. -/
def ackFollowing : Int → List AckRange → List (Int × Int)
  | _, [] => []
  | prevSmallest, r :: rs =>
    let lg := prevSmallest - (r.gap : Int) - 2
    let sm := lg - (r.len : Int)
    (sm, lg) :: ackFollowing sm rs

/- RFC 9000 §19.3.1, verbatim:

   Each ACK Range consists of alternating Gap and ACK Range Length
   values in descending packet number order.  ACK Ranges can be
   repeated.  The number of Gap and ACK Range Length values is
   determined by the ACK Range Count field; one of each value is present
   for each value in the ACK Range Count field.

   ACK Ranges are structured as shown in Figure 26.

   ACK Range {
     Gap (i),
     ACK Range Length (i),
   }

                           Figure 26: ACK Ranges

   The fields that form each ACK Range are:

   Gap:  A variable-length integer indicating the number of contiguous
      unacknowledged packets preceding the packet number one lower than
      the smallest in the preceding ACK Range.

   ACK Range Length:  A variable-length integer indicating the number of
      contiguous acknowledged packets preceding the largest packet
      number, as determined by the preceding Gap.

   Gap and ACK Range Length values use a relative integer encoding for
   efficiency.  Though each encoded value is positive, the values are
   subtracted, so that each ACK Range describes progressively lower-
   numbered packets.

   Each ACK Range acknowledges a contiguous range of packets by
   indicating the number of acknowledged packets that precede the
   largest packet number in that range.  A value of 0 indicates that
   only the largest packet number is acknowledged.  Larger ACK Range
   values indicate a larger range, with corresponding lower values for
   the smallest packet number in the range.  Thus, given a largest
   packet number for the range, the smallest value is determined by the
   following formula:

      smallest = largest - ack_range

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.

   The largest value for an ACK Range is determined by cumulatively
   subtracting the size of all preceding ACK Range Lengths and Gaps.

   Each Gap indicates a range of packets that are not being
   acknowledged.  The number of packets in the gap is one higher than
   the encoded value of the Gap field.

   The value of the Gap field establishes the largest packet number
   value for the subsequent ACK Range using the following formula:

      largest = previous_smallest - gap - 2

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
/-- 19.3: the First ACK Range covers `largest - firstRange ..= largest`. -/
def ackIntervals (largest firstRange : Nat) (ranges : List AckRange) : List (Int × Int) :=
  let sm : Int := (largest : Int) - (firstRange : Int)
  (sm, (largest : Int)) :: ackFollowing sm ranges

/- RFC 9000 §19.3.1, verbatim:

   If any computed packet number is negative, an endpoint MUST generate
   a connection error of type FRAME_ENCODING_ERROR.
-/
/-- 19.3.1: "If any computed packet number is negative". -/
def AckNegative (largest firstRange : Nat) (ranges : List AckRange) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 < 0

/- RFC 9000 §19.3.1, verbatim:

   An ACK Range acknowledges all packets between the smallest packet
   number and the largest, inclusive.
-/
/-- 19.3.1: the packet numbers an ACK frame acknowledges ("all packets
between the smallest packet number and the largest, inclusive"). -/
def AckAcknowledges (largest firstRange : Nat) (ranges : List AckRange) (pn : Nat) : Prop :=
  ∃ iv ∈ ackIntervals largest firstRange ranges, iv.1 ≤ (pn : Int) ∧ (pn : Int) ≤ iv.2

/- RFC 9000 §19.3, verbatim:

   ACK Frame {
     Type (i) = 0x02..0x03,
     Largest Acknowledged (i),
     ACK Delay (i),
     ACK Range Count (i),
     First ACK Range (i),
     ACK Range (..) ...,
     [ECN Counts (..)],
   }

   ACK Delay:  A variable-length integer encoding the acknowledgment
      delay in microseconds; see Section 13.2.5.  It is decoded by
      multiplying the value in the field by 2 to the power of the
      ack_delay_exponent transport parameter sent by the sender of the
      ACK frame; see Section 18.2.  Compared to simply expressing the
      delay as an integer, this encoding allows for a larger range of
      values within the same number of bytes, at the cost of lower
      resolution.
-/
/-- 19.3: ACK Delay in microseconds is the field times
2^ack_delay_exponent (a transport parameter of the ACK's sender). -/
def ackDelayMicros (ackDelayExponent field : Nat) : Nat := field * 2 ^ ackDelayExponent


/-! ## Frame encoding (RFC 9000 section 19) -/

/- RFC 9000 §12.4, verbatim:

   Each frame begins with a Frame Type, indicating its type, followed by
   additional type-dependent fields:

   Frame {
     Frame Type (i),
     Type-Dependent Fields (..),
   }

   The Frame Type in ACK, STREAM, MAX_STREAMS, STREAMS_BLOCKED, and
   CONNECTION_CLOSE frames is used to carry other frame-specific flags.
   For all other frames, the Frame Type field simply identifies the
   frame.
-/
/-- The fields after the Frame Type, for wire type value `t`. `atEnd` holds
when the frame is the last thing in the packet payload; a STREAM frame with
the LEN bit clear extends to the end of the packet (19.8), so it needs
`atEnd`. Field values are bounded by the varint encodings. -/
def BodyEnc (atEnd : Prop) : Frame → Nat → Bytes → Prop
  | .padding, t, b => t = 0x00 ∧ b = []
  | .ping, t, b => t = 0x01 ∧ b = []
  | .ack largest delay first ranges ecn, t, b =>
      t = (if ecn.isSome then 0x03 else 0x02) ∧
      VarintsEnc
        ([largest, delay, ranges.length, first] ++
          (ranges.flatMap fun r => [r.gap, r.len]) ++
          (match ecn with
            | some e => [e.ect0, e.ect1, e.ce]
            | none => []))
        b
  | .resetStream s e fs, t, b => t = 0x04 ∧ VarintsEnc [s, e, fs] b
  | .stopSending s e, t, b => t = 0x05 ∧ VarintsEnc [s, e] b
  | .crypto off data, t, b =>
      t = 0x06 ∧ ∃ h, VarintsEnc [off, data.length] h ∧ b = h ++ data
  | .newToken tok, t, b =>
      t = 0x07 ∧ ∃ h, VarintsEnc [tok.length] h ∧ b = h ++ tok
  | .stream s off data fin, t, b =>
      ∃ offBit lenBit : Bool,
        t = 0x08 + 4 * offBit.toNat + 2 * lenBit.toNat + fin.toNat ∧
        -- 19.8: OFF clear means the data starts at offset 0.
        (offBit = false → off = 0) ∧
        -- 19.8: LEN clear means the data runs to the end of the packet.
        (lenBit = false → atEnd) ∧
        ∃ h, VarintsEnc ([s] ++ (if offBit then [off] else []) ++
                (if lenBit then [data.length] else [])) h ∧
          b = h ++ data
  | .maxData n, t, b => t = 0x10 ∧ VarintsEnc [n] b
  | .maxStreamData s n, t, b => t = 0x11 ∧ VarintsEnc [s, n] b
  | .maxStreams d n, t, b => t = (if d = .bidi then 0x12 else 0x13) ∧ VarintsEnc [n] b
  | .dataBlocked n, t, b => t = 0x14 ∧ VarintsEnc [n] b
  | .streamDataBlocked s n, t, b => t = 0x15 ∧ VarintsEnc [s, n] b
  | .streamsBlocked d n, t, b => t = (if d = .bidi then 0x16 else 0x17) ∧ VarintsEnc [n] b
  | .newConnectionId seq rpt cid tok, t, b =>
      t = 0x18 ∧
      -- 19.15: Length is 8 bits; values below 1 or above 20 are invalid.
      1 ≤ cid.length ∧ cid.length ≤ 20 ∧
      -- 19.15: Stateless Reset Token is 128 bits.
      tok.length = 16 ∧
      ∃ h, VarintsEnc [seq, rpt] h ∧ b = h ++ [UInt8.ofNat cid.length] ++ cid ++ tok
  | .retireConnectionId seq, t, b => t = 0x19 ∧ VarintsEnc [seq] b
  -- 19.17, 19.18: Data is 64 bits.
  | .pathChallenge d, t, b => t = 0x1a ∧ d.length = 8 ∧ b = d
  | .pathResponse d, t, b => t = 0x1b ∧ d.length = 8 ∧ b = d
  | .connectionCloseQuic e ft reason, t, b =>
      t = 0x1c ∧ ∃ h, VarintsEnc [e, ft, reason.length] h ∧ b = h ++ reason
  | .connectionCloseApp e reason, t, b =>
      -- 19.19: type 0x1d has no Frame Type field.
      t = 0x1d ∧ ∃ h, VarintsEnc [e, reason.length] h ∧ b = h ++ reason
  | .handshakeDone, t, b => t = 0x1e ∧ b = []

/- RFC 9000 §12.4, verbatim:

   An endpoint MUST treat the receipt of a frame of unknown type as a
   connection error of type FRAME_ENCODING_ERROR.

   The Frame Type field uses a variable-length integer encoding (see
   Section 16), with one exception.  To ensure simple and efficient
   implementations of frame parsing, a frame type MUST use the shortest
   possible encoding.  For frame types defined in this document, this
   means a single-byte encoding, even though it is possible to encode
   these values as a two-, four-, or eight-byte variable-length integer.
   For instance, though 0x4001 is a legitimate two-byte encoding for a
   variable-length integer with a value of 1, PING frames are always
   encoded as a single byte with the value 0x01.  This rule applies to
   all current and future QUIC frame types.  An endpoint MAY treat the
   receipt of a frame type that uses a longer encoding than necessary as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- A frame on the wire, as a receiver reads it: the Frame Type is a varint
in any length (a longer-than-needed type is still the same frame; 12.4 lets
the receiver treat it as an error, which `ItemsViolation` states), and
`minimal` records whether the type used the shortest encoding. -/
def FrameWire (atEnd : Prop) (f : Frame) (minimal : Bool) (bs : Bytes) : Prop :=
  ∃ t tb body,
    bs = tb ++ body ∧ VarintEnc t tb ∧
    (minimal = true ↔ tb.length = varintMinLen t) ∧
    BodyEnc atEnd f t body

/- RFC 9000 §12.4, verbatim:

   The Frame Type field uses a variable-length integer encoding (see
   Section 16), with one exception.  To ensure simple and efficient
   implementations of frame parsing, a frame type MUST use the shortest
   possible encoding.  For frame types defined in this document, this
   means a single-byte encoding, even though it is possible to encode
   these values as a two-, four-, or eight-byte variable-length integer.
   For instance, though 0x4001 is a legitimate two-byte encoding for a
   variable-length integer with a value of 1, PING frames are always
   encoded as a single byte with the value 0x01.  This rule applies to
   all current and future QUIC frame types.  An endpoint MAY treat the
   receipt of a frame type that uses a longer encoding than necessary as
   a connection error of type PROTOCOL_VIOLATION.
-/
/-- A frame as a sender must write it: 12.4 "a frame type MUST use the
shortest possible encoding" (for the types of RFC 9000, one byte). -/
def FrameEnc (atEnd : Prop) (f : Frame) (bs : Bytes) : Prop := FrameWire atEnd f true bs

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   Packet Payload {
     Frame (8..) ...,
   }

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- 12.4: a payload is a sequence of complete frames. `PrefixParse bs items
rest` says that `bs` starts with the complete frames `items` (with their
type-minimality flags) and `rest` follows them. A frame counts as last when
nothing follows it in `bs`. -/
inductive PrefixParse : Bytes → List (Frame × Bool) → Bytes → Prop
  | here {bs} : PrefixParse bs [] bs
  | step {f m enc r items rest} :
      FrameWire (r = []) f m enc → PrefixParse r items rest →
      PrefixParse (enc ++ r) ((f, m) :: items) rest

/- RFC 9001 §6, verbatim:

   This mechanism replaces the key update mechanism of TLS, which relies
   on KeyUpdate messages sent using 1-RTT encryption keys.  Endpoints
   MUST NOT send a TLS KeyUpdate message.  Endpoints MUST treat the
   receipt of a TLS KeyUpdate message as a connection error of type
   0x010a, equivalent to a fatal TLS alert of unexpected_message; see
   Section 4.8.
-/
/-- `rest` does not start with any valid frame: an unknown type (12.4: type
values outside 0x00..0x1e), a truncated type or field, a length that runs
past the payload, or a NEW_CONNECTION_ID Length outside 1..20. -/
def NoFrameAt (rest : Bytes) : Prop :=
  rest ≠ [] ∧ ¬ ∃ f m enc r, rest = enc ++ r ∧ FrameWire (r = []) f m enc

/-! ## Receiver state used by the section 19 rules -/

/-! ## TLS handshake message framing in the CRYPTO stream

RFC 9001 section 6: "Endpoints MUST NOT send a TLS KeyUpdate message.
Endpoints MUST treat the receipt of a TLS KeyUpdate message as a connection
error of type 0x010a, equivalent to a fatal TLS alert of unexpected_message".
Finding a KeyUpdate message in the CRYPTO stream of an encryption level
(RFC 9000 19.6: a stream per level) needs the TLS handshake message framing
of RFC 8446 section 4, and only that. -/

/- RFC 8446 §4, verbatim:

      enum {
          client_hello(1),
          server_hello(2),
          new_session_ticket(4),
          end_of_early_data(5),
          encrypted_extensions(8),
          certificate(11),
          certificate_request(13),
          certificate_verify(15),
          finished(20),
          key_update(24),
          message_hash(254),
          (255)
      } HandshakeType;
-/
/-- RFC 8446 section 4: `enum { ... key_update(24), ... } HandshakeType`. -/
def tlsKeyUpdateType : Nat := 24

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- RFC 8446 section 4: a handshake message is `HandshakeType msg_type;
uint24 length; body`, where length is the number of body bytes.
`TlsMsgAt s o`: a message starts at offset `o` of the in-order CRYPTO stream
bytes `s`. The first starts at 0, and each later one right after the body of
the one before it. -/
inductive TlsMsgAt (s : Bytes) : Nat → Prop
  | first : TlsMsgAt s 0
  | next {o} : TlsMsgAt s o → o + 4 ≤ s.length →
      TlsMsgAt s (o + 4 + beNat ((s.drop (o + 1)).take 3))

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- The msg_type byte of a message of type `t` is in `s`. -/
def TlsMsgStarted (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o < s.length ∧ (s.getD o 0).toNat = t

/- RFC 8446 §4, verbatim:

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;
-/
/-- A whole message of type `t` (header and body) is in `s`. -/
def TlsMsgWhole (t : Nat) (s : Bytes) : Prop :=
  ∃ o, TlsMsgAt s o ∧ o + 4 ≤ s.length ∧ (s.getD o 0).toNat = t ∧
    o + 4 + beNat ((s.drop (o + 1)).take 3) ≤ s.length

/- RFC 9000 §12.4, verbatim:

   The payload of QUIC packets, after removing packet protection,
   consists of a sequence of complete frames, as shown in Figure 11.
   Version Negotiation, Stateless Reset, and Retry packets do not
   contain frames.

   Packet Payload {
     Frame (8..) ...,
   }

   The payload of a packet that contains frames MUST contain at least
   one frame, and MAY contain multiple frames and multiple frame types.
   An endpoint MUST treat receipt of a packet containing no frames as a
   connection error of type PROTOCOL_VIOLATION.  Frames always fit
   within a single QUIC packet and cannot span multiple packets.
-/
/-- The encoding of a frame sequence, as a sender writes it. -/
inductive FramesEnc : List Frame → Bytes → Prop
  | nil : FramesEnc [] []
  | cons {f fs enc rest} : FrameEnc (fs = []) f enc → FramesEnc fs rest →
      FramesEnc (f :: fs) (enc ++ rest)


/-! ## Versions (RFC 9000 17.2, RFC 9369 3.1, 3.2) -/

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Long Packet Type:  The next two bits (those with a mask of 0x30) of
      byte 0 contain a packet type.  Packet types are listed in Table 5.
-/
inductive LongType | initial | zeroRtt | handshake | retry
  deriving DecidableEq, Repr

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Long Packet Type:  The next two bits (those with a mask of 0x30) of
      byte 0 contain a packet type.  Packet types are listed in Table 5.
-/
/- RFC 9369 §3.2, verbatim:

   All version 2 Long Header packet types are different.  The Type field
   values are:

   *  Initial: 0b01

   *  0-RTT: 0b10

   *  Handshake: 0b11

   *  Retry: 0b00
-/
/-- RFC 9000 17.2 Table 5 (version 1) and RFC 9369 3.2 (version 2): the Long
Packet Type bits. -/
def LongType.bits : Version → LongType → Nat
  | .v1, .initial => 0 | .v1, .zeroRtt => 1 | .v1, .handshake => 2 | .v1, .retry => 3
  | .v2, .initial => 1 | .v2, .zeroRtt => 2 | .v2, .handshake => 3 | .v2, .retry => 0

/- RFC 9000 §17.2, verbatim:

   Long Header Packet {
     Header Form (1) = 1,
     Fixed Bit (1) = 1,
     Long Packet Type (2),
     Type-Specific Bits (4),
     Version (32),
     Destination Connection ID Length (8),
     Destination Connection ID (0..160),
     Source Connection ID Length (8),
     Source Connection ID (0..160),
     Type-Specific Payload (..),
   }

   Long Packet Type:  The next two bits (those with a mask of 0x30) of
      byte 0 contain a packet type.  Packet types are listed in Table 5.
-/
/- RFC 9369 §3.2, verbatim:

   All version 2 Long Header packet types are different.  The Type field
   values are:

   *  Initial: 0b01

   *  0-RTT: 0b10

   *  Handshake: 0b11

   *  Retry: 0b00
-/
/-- The long packet type a pair of type bits names in a version. -/
def LongType.ofBits : Version → Nat → LongType
  | .v1, 0 => .initial | .v1, 1 => .zeroRtt | .v1, 2 => .handshake | .v1, _ => .retry
  | .v2, 1 => .initial | .v2, 2 => .zeroRtt | .v2, 3 => .handshake | .v2, _ => .retry


end QuicSpec

end
