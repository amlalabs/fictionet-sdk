import Http3.Spec.ProtoSpec
import Qpack.Facts.ProtoSpec
import WirePrelude
import WireVarint

section

namespace Http3Spec
/-- RFC 9000 section 16: choosing a wider encoding never admits a value
outside the sixty-two-bit domain. -/
theorem varintEncoding_bound {v : Nat} {bs : Bytes} (h : VarintEncoding v bs) :
    v < 2 ^ 62 :=
  Wire.Varint.encodes_bound h

theorem varintEncoding_refuses {v : Nat} (large : 2 ^ 62 ≤ v) (bs : Bytes) :
    ¬ VarintEncoding v bs :=
  Wire.Varint.encodes_refuses large bs

namespace FrameType
end FrameType
namespace StreamType
end StreamType
namespace SettingId
end SettingId
theorem protocol_semantics_byte (byte : UInt8) : protocolByte (semanticsByte byte) = byte := rfl
theorem semantics_protocol_byte (byte : Wire.Byte) : semanticsByte (protocolByte byte) = byte := rfl
theorem protocol_semantics_bytes (bytes : Bytes) : protocolBytes (semanticsBytes bytes) = bytes := by
  simp [protocolBytes, semanticsBytes, List.map_map, Function.comp_def, protocol_semantics_byte]
theorem semantics_protocol_bytes (bytes : Wire.Bytes) : semanticsBytes (protocolBytes bytes) = bytes := by
  simp [protocolBytes, semanticsBytes, List.map_map, Function.comp_def, semantics_protocol_byte]

/-! ## Reading a stream's octets (§6.2, §7.1)

A QUIC stream is an ordered byte stream (RFC 9000 Section 2). A peer's
unidirectional stream starts with its type, and a push stream then has its
push ID, each one variable-length integer (`decodeVarint`, §6.2, §6.2.2). The
rest of a control, request or push stream is frames: `splitFrame` takes one
frame off the front of the octets, or returns `none` while the octets end
inside it (§7.1), and `checkPayload` gives its meaning by type alone, with
the errors its layout requires (§7.1, §7.2). -/

/- RFC 9000 §2, verbatim:

   Streams in QUIC provide a lightweight, ordered byte-stream
   abstraction to an application.  Streams can be unidirectional or
   bidirectional.

   Streams can be created by sending data.  Other processes associated
   with stream management -- ending, canceling, and managing flow
   control -- are all designed to impose minimal overheads.  For
   instance, a single STREAM frame (Section 19.8) can open, carry data
   for, and close a stream.  Streams can also be long-lived and can last
   the entire duration of a connection.

   Streams can be created by either endpoint, can concurrently send data
   interleaved with other streams, and can be canceled.  QUIC does not
   provide any means of ensuring ordering between bytes on different
   streams.

   QUIC allows for an arbitrary number of streams to operate
   concurrently and for an arbitrary amount of data to be sent on any
   stream, subject to flow control constraints and stream limits; see
   Section 4.
-/

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.

   Note that an endpoint is not required to grant additional credits to
   create more unidirectional streams if its peer consumes all the
   initial credits before creating the critical unidirectional streams.
   Endpoints SHOULD create the HTTP control stream as well as the
   unidirectional streams required by mandatory extensions (such as the
   QPACK encoder and decoder streams) first, and then create additional
   streams as allowed by their peer.

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.

   As certain stream types can affect connection state, a recipient
   SHOULD NOT discard data from incoming unidirectional streams prior to
   reading the stream type.

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.

   A sender can close or reset a unidirectional stream unless otherwise
   specified.  A receiver MUST tolerate unidirectional streams being
   closed or reset prior to the reception of the unidirectional stream
   header.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §7.1, verbatim:

   All frames have the following format:

   HTTP/3 Frame Format {
     Type (i),
     Length (i),
     Frame Payload (..),
   }

                       Figure 3: HTTP/3 Frame Format

   A frame includes the following fields:

   Type:  A variable-length integer that identifies the frame type.

   Length:  A variable-length integer that describes the length in bytes
      of the Frame Payload.

   Frame Payload:  A payload, the semantics of which are determined by
      the Type field.

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- A frame split from a stream leaves strictly fewer octets, so splitting
until `none` stops (§7.1). -/
theorem splitFrame_shorter {bs rest : Bytes} {r : RawFrame}
    (h : splitFrame bs = some (r, rest)) : rest.length < bs.length := by
  unfold splitFrame at h
  cases h1 : decodeVarint bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨t, r1⟩ := p
    have hr1 : r1.length < bs.length := Wire.Varint.decode_shorter h1
    cases h2 : decodeVarint r1 with
    | none => simp [h1, h2] at h
    | some q =>
      obtain ⟨len, r2⟩ := q
      have hr2 : r2.length ≤ r1.length := Nat.le_of_lt (Wire.Varint.decode_shorter h2)
      simp only [h1, h2] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp only [List.length_drop]
        omega

end Http3Spec

end
