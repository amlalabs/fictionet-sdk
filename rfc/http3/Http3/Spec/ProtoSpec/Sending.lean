import Http3.Spec.ProtoSpec.PseudoHeaders

section

namespace Http3Spec

/-! ## 8. Sending: encodings -/

/- RFC 9114 §7.2.4, verbatim:

   The payload of a SETTINGS frame consists of zero or more parameters.
   Each parameter consists of a setting identifier and a value, both
   encoded as QUIC variable-length integers.
-/

/-- `SettingsEncoding ps bs`: `bs` is a SETTINGS payload for the parameters `ps`, in
order, each "a setting identifier and a value, both encoded as QUIC variable-length
integers" (§7.2.4, Figure 7). -/
inductive SettingsEncoding : List Setting → Bytes → Prop where
  | nil : SettingsEncoding [] []
  | cons {s : Setting} {ps : List Setting} {a b rest : Bytes} :
      VarintEncoding s.id a → VarintEncoding s.value b → SettingsEncoding ps rest →
      SettingsEncoding (s :: ps) (a ++ b ++ rest)

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/-- `PayloadEncoding f p`: `p` is a Frame Payload for `f` that contains "exactly the
fields identified in its description" (§7.1, §7.2). -/
def PayloadEncoding : Frame → Bytes → Prop
  | .data d, p => p = d
  | .headers fs, p => p = fs
  | .cancelPush v, p => VarintEncoding v p
  | .settings ps, p => SettingsEncoding ps p
  | .pushPromise v fs, p => ∃ a, VarintEncoding v a ∧ p = a ++ fs
  | .goaway v, p => VarintEncoding v p
  | .maxPushId v, p => VarintEncoding v p
  | .unknown t d, p =>
    isDefinedFrameType t = false ∧ isReservedH2FrameType t = false ∧ p = d

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/- RFC 9114 §10.8, verbatim:

   Several protocol elements contain nested length elements, typically
   in the form of frames with an explicit length containing variable-
   length integers.  This could pose a security risk to an incautious
   implementer.  An implementation MUST ensure that the length of a
   frame exactly matches the length of the fields it contains.
-/

/-- `EncodesFrame f bs`: `bs` is an encoding of frame `f` (§7.1, Figure 3): Type (i),
Length (i), Frame Payload, where the Length field is exactly the payload length
(§7.1, §10.8: "the length of a frame exactly matches the length of the fields it
contains"). A frame whose payload length exceeds 2^62 - 1 has no encoding. -/
def EncodesFrame (f : Frame) (bs : Bytes) : Prop :=
  ∃ te le p, VarintEncoding f.type te ∧ PayloadEncoding f p ∧ VarintEncoding p.length le ∧
    bs = te ++ le ++ p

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

/-- What a unidirectional stream an endpoint opens starts with (§6.2, Figures 1 and 2). -/
inductive UniHeader where
  /-- Stream type 0x00 (§6.2.1). -/
  | control
  /-- Stream type 0x01 then the push ID (§6.2.2). -/
  | push (pushId : Nat)
  /-- Stream type 0x02 or 0x03 (RFC 9204 §4.2). -/
  | qpack (encoder : Bool)
  /-- A reserved stream type 0x1f * N + 0x21, which "can be sent when application-layer
  padding is desired" (§6.2.3). -/
  | reserved (type : Nat)
  /-- An unsupported extension type that does not change existing protocol semantics
  may be sent without negotiation (§6.2). Permission is checked by
  `CanOpenUnknownStream`; the bytes here encode only its type. -/
  | unknown (type : Nat)
  deriving DecidableEq, Repr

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

/- RFC 9114 §6.2.3, verbatim:

   Stream types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored.  These streams have no semantics, and they can be
   sent when application-layer padding is desired.  They MAY also be
   sent on connections where no data is currently being transferred.
   Endpoints MUST NOT consider these streams to have any meaning upon
   receipt.

   The payload and length of the stream are selected in any manner the
   sending implementation chooses.  When sending a reserved stream type,
   the implementation MAY either terminate the stream cleanly or reset
   it.  When resetting the stream, either the H3_NO_ERROR error code or
   a reserved error code (Section 8.1) SHOULD be used.
-/

/-- `EncodesUniHeader h bs`: `bs` is an encoding of the stream header `h` (§6.2,
§6.2.2, §6.2.3). A reserved type must be of the form 0x1f * N + 0x21. -/
def EncodesUniHeader : UniHeader → Bytes → Prop
  | .control, bs => VarintEncoding StreamType.control bs
  | .push v, bs => ∃ a b, VarintEncoding StreamType.push a ∧ VarintEncoding v b ∧ bs = a ++ b
  | .qpack true, bs => VarintEncoding StreamType.qpackEncoder bs
  | .qpack false, bs => VarintEncoding StreamType.qpackDecoder bs
  | .reserved t, bs => isGrease t = true ∧ VarintEncoding t bs
  | .unknown t, bs =>
    t ≠ StreamType.control ∧ t ≠ StreamType.push ∧
    t ≠ StreamType.qpackEncoder ∧ t ≠ StreamType.qpackDecoder ∧ VarintEncoding t bs

/-! ## 9. Sending: rules -/

/- RFC 9114 §7.2.4, verbatim:

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/-- Rules on a frame's own content that every sender follows.

* SETTINGS: "The same setting identifier MUST NOT occur more than once" (RFC 9114
  §7.2.4); the reserved HTTP/2 identifiers "MUST NOT be sent" (RFC 9114 §7.2.4.1).
* Every frame has an actual wire encoding, including all integer and payload-length
  bounds (§7.1, RFC 9000 §16).
* A frame of an undefined type: never a reserved HTTP/2 type, which "MUST NOT be sent"
  (RFC 9114 §7.2.8). Other undefined types are reserved types (§7.2.8) or extension types
  (§9). -/
def SendableFrame (f : Frame) : Prop :=
  (∃ bytes, EncodesFrame f bytes) ∧
  match f with
  | .settings ps => hasDup (ps.map (·.id)) = false ∧
    ∀ s ∈ ps, isReservedH2Setting s.id = false
  | .unknown t _ => isReservedH2FrameType t = false ∧ isDefinedFrameType t = false
  | _ => True

/- RFC 9114 §7.2.1, verbatim:

   DATA frames (type=0x00) convey arbitrary, variable-length sequences
   of bytes associated with HTTP request or response content.

   DATA frames MUST be associated with an HTTP request or response.  If
   a DATA frame is received on a control stream, the recipient MUST
   respond with a connection error of type H3_FRAME_UNEXPECTED.

   DATA Frame {
     Type (i) = 0x00,
     Length (i),
     Data (..),
   }

                            Figure 4: DATA Frame
-/

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- The DATA length of a frame (0 for other frames) (§7.2.1, §4.1.2). -/
def Frame.dataLen : Frame → Nat
  | .data d => d.length
  | _ => 0

end Http3Spec

end
