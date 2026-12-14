import Http3.Spec.ProtoSpec.Frames

section

namespace Http3Spec

/-! ## 5. Settings values (§7.2.4.1, §7.2.4.2, §4.2.2) -/

/- RFC 9114 §7.2.4.2, verbatim:

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.
-/

/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:
-/

/-- The settings this spec understands, as the receiver applies them. "All settings
begin at an initial value" (§7.2.4.2); SETTINGS_MAX_FIELD_SECTION_SIZE defaults to
unlimited (`none`) (§7.2.4.1). The two QPACK settings are HTTP/3 settings as well
("QPACK defines two settings for the HTTP/3 SETTINGS frame", RFC 9204 §5), each with
default zero. What they mean for field compression is in the QPACK spec; their
values are here because the 0-RTT rules of §7.2.4.2 cover every setting. -/
structure SettingsValues where
  maxFieldSectionSize : Option Nat := none
  qpackMaxTableCapacity : Nat := 0
  qpackBlockedStreams : Nat := 0
  deriving DecidableEq, Repr

/- RFC 9114 §7.2.4, verbatim:

   The SETTINGS frame (type=0x04) conveys configuration parameters that
   affect how endpoints communicate, such as preferences and constraints
   on peer behavior.  Individually, a SETTINGS parameter can also be
   referred to as a "setting"; the identifier and value of each setting
   parameter can be referred to as a "setting identifier" and a "setting
   value".

   SETTINGS frames always apply to an entire HTTP/3 connection, never a
   single stream.  A SETTINGS frame MUST be sent as the first frame of
   each control stream (see Section 6.2.1) by each peer, and it MUST NOT
   be sent subsequently.  If an endpoint receives a second SETTINGS
   frame on the control stream, the endpoint MUST respond with a
   connection error of type H3_FRAME_UNEXPECTED.

   SETTINGS frames MUST NOT be sent on any stream other than the control
   stream.  If an endpoint receives a SETTINGS frame on a different
   stream, the endpoint MUST respond with a connection error of type
   H3_FRAME_UNEXPECTED.

   SETTINGS parameters are not negotiated; they describe characteristics
   of the sending peer that can be used by the receiving peer.  However,
   a negotiation can be implied by the use of SETTINGS: each peer uses
   SETTINGS to advertise a set of supported values.  The definition of
   the setting would describe how each peer combines the two sets to
   conclude which choice will be used.  SETTINGS does not provide a
   mechanism to identify when the choice takes effect.

   Different values for the same parameter can be advertised by each
   peer.  For example, a client might be willing to consume a very large
   response field section, while servers are more cautious about request
   size.

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.

   The payload of a SETTINGS frame consists of zero or more parameters.
   Each parameter consists of a setting identifier and a value, both
   encoded as QUIC variable-length integers.

   Setting {
     Identifier (i),
     Value (i),
   }

   SETTINGS Frame {
     Type (i) = 0x04,
     Length (i),
     Setting (..) ...,
   }

                          Figure 7: SETTINGS Frame

   An implementation MUST ignore any parameter with an identifier it
   does not understand.
-/

/-- The value of identifier `id` in a parameter list, if present. A list with a repeated
identifier is only accepted by a receiver that chose not to reject it (§7.2.4); this
takes the first occurrence. -/
def lookupSetting (ps : List Setting) (id : Nat) : Option Nat :=
  (ps.find? (fun s => s.id == id)).map (·.value)

/- RFC 9114 §7.2.4, verbatim:

   An implementation MUST ignore any parameter with an identifier it
   does not understand.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers of the format 0x1f * N + 0x21 for non-negative
   integer values of N are reserved to exercise the requirement that
   unknown identifiers be ignored.  Such settings have no defined
   meaning.  Endpoints SHOULD include at least one such setting in their
   SETTINGS frame.  Endpoints MUST NOT consider such settings to have
   any meaning upon receipt.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.
-/

/- RFC 9114 §9, verbatim:

   Implementations MUST ignore unknown or unsupported values in all
   extensible protocol elements.  Implementations MUST discard data or
   abort reading on unidirectional streams that have unknown or
   unsupported types.  This means that any of these extension points can
   be safely used by extensions without prior arrangement or
   negotiation.  However, where a known frame type is required to be in
   a specific location, such as the SETTINGS frame as the first frame of
   the control stream (see Section 6.2.1), an unknown frame type does
   not satisfy that requirement and SHOULD be treated as an error.
-/

/-- Applying a received SETTINGS frame: "When the SETTINGS frame arrives, any settings
are changed to their new values" (§7.2.4.2), a setting absent from the frame keeps
its default, and "An implementation MUST ignore any parameter with an identifier it
does not understand" (§7.2.4), which includes the reserved identifiers 0x1f * N +
0x21 (§7.2.4.1). -/
def SettingsValues.ofParams (ps : List Setting) : SettingsValues :=
  { maxFieldSectionSize := lookupSetting ps SettingId.maxFieldSectionSize
    qpackMaxTableCapacity := (lookupSetting ps SettingId.qpackMaxTableCapacity).getD 0
    qpackBlockedStreams := (lookupSetting ps SettingId.qpackBlockedStreams).getD 0 }

/- RFC 9114 §7.2.2, verbatim:

   The HEADERS frame (type=0x01) is used to carry an HTTP field section
   that is encoded using QPACK.  See [QPACK] for more details.

   HEADERS Frame {
     Type (i) = 0x01,
     Length (i),
     Encoded Field Section (..),
   }

                          Figure 5: HEADERS Frame

   HEADERS frames can only be sent on request streams or push streams.
   If a HEADERS frame is received on a control stream, the recipient
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.5, verbatim:

   The PUSH_PROMISE frame (type=0x05) is used to carry a promised
   request header section from server to client on a request stream.

   PUSH_PROMISE Frame {
     Type (i) = 0x05,
     Length (i),
     Push ID (i),
     Encoded Field Section (..),
   }

                        Figure 8: PUSH_PROMISE Frame

   The payload consists of:

   Push ID:  A variable-length integer that identifies the server push
      operation.  A push ID is used in push stream headers (Section 4.6)
      and CANCEL_PUSH frames.

   Encoded Field Section:  QPACK-encoded request header fields for the
      promised response.  See [QPACK] for more details.

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.

   A server MAY use the same push ID in multiple PUSH_PROMISE frames.
   If so, the decompressed request header sets MUST contain the same
   fields in the same order, and both the name and the value in each
   field MUST be exact matches.  Clients SHOULD compare the request
   header sections for resources promised multiple times.  If a client
   receives a push ID that has already been promised and detects a
   mismatch, it MUST respond with a connection error of type
   H3_GENERAL_PROTOCOL_ERROR.  If the decompressed field sections match
   exactly, the client SHOULD associate the pushed content with each
   stream on which a PUSH_PROMISE frame was received.

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.

   If a PUSH_PROMISE frame is received on the control stream, the client
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   See Section 4.6 for a description of the overall server push
   mechanism.
-/

/-- A decompressed field list: (name, value) pairs in order, as QPACK yields them
(§7.2.2, §7.2.5). This must be the actual decompression of the accompanying encoded
field section; a caller cannot substitute unrelated fields. QPACK conformance is
the RFC 9204 boundary, not a second choice of HTTP/3 meaning. -/
abbrev FieldList := List (Bytes × Bytes)

/-- Byte-preserving projection into the shared HTTP meaning. QPACK metadata
(the N bit) stays with its `Qpack.FieldLine`; HTTP grammar sees these octets. -/
def semanticsByte (byte : UInt8) : Wire.Byte := ⟨byte.toBitVec⟩
def protocolByte (byte : Wire.Byte) : UInt8 := UInt8.ofBitVec byte.bv
def semanticsBytes (bytes : Bytes) : Wire.Bytes := bytes.map semanticsByte
def protocolBytes (bytes : Wire.Bytes) : Bytes := bytes.map protocolByte
def semanticsField (field : Bytes × Bytes) : HttpSemantics.Field :=
  ⟨semanticsBytes field.1, semanticsBytes field.2⟩
def semanticsFields (fields : FieldList) : List HttpSemantics.Field := fields.map semanticsField

/- RFC 9114 §4.2.2, verbatim:

   An HTTP/3 implementation MAY impose a limit on the maximum size of
   the message header it will accept on an individual HTTP message.  A
   server that receives a larger header section than it is willing to
   handle can send an HTTP 431 (Request Header Fields Too Large) status
   code ([RFC6585]).  A client can discard responses that it cannot
   process.  The size of a field list is calculated based on the
   uncompressed size of fields, including the length of the name and
   value in bytes plus an overhead of 32 bytes for each field.
-/

/- RFC 9114 §4.2.2, verbatim:

   If an implementation wishes to advise its peer of this limit, it can
   be conveyed as a number of bytes in the
   SETTINGS_MAX_FIELD_SECTION_SIZE parameter.  An implementation that
   has received this parameter SHOULD NOT send an HTTP message header
   that exceeds the indicated size, as the peer will likely refuse to
   process it.  However, an HTTP message can traverse one or more
   intermediaries before reaching the origin server; see Section 3.7 of
   [HTTP].  Because this limit is applied separately by each
   implementation that processes the message, messages below this limit
   are not guaranteed to be accepted.
-/

/-- "The size of a field list is calculated based on the uncompressed size of fields,
including the length of the name and value in bytes plus an overhead of 32 bytes
for each field" (§4.2.2). A peer that received SETTINGS_MAX_FIELD_SECTION_SIZE
"SHOULD NOT send an HTTP message header that exceeds the indicated size" (§4.2.2). -/
def fieldListSize (fs : FieldList) : Nat :=
  fs.foldl (fun acc f => acc + f.1.length + f.2.length + 32) 0


end Http3Spec

end
