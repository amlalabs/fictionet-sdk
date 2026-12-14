import Http3.Spec.ProtoSpec.Errors

section

namespace Http3Spec

/-! ## 4. Frames (§7.1, §7.2) -/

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

/-- One SETTINGS parameter: an identifier and a value, both variable-length integers
(§7.2.4). -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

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

/-- A decoded HTTP/3 frame: the meaning of a valid frame (§7.2). Field sections are
QPACK-encoded bytes, opaque at this layer (§7.2.2, §7.2.5). -/
inductive Frame where
  /-- DATA (type 0x00): arbitrary bytes of request or response content (§7.2.1). -/
  | data (payload : Bytes)
  /-- HEADERS (type 0x01): a QPACK-encoded field section (§7.2.2). -/
  | headers (fieldSection : Bytes)
  /-- CANCEL_PUSH (type 0x03): the push ID being cancelled (§7.2.3). -/
  | cancelPush (pushId : Nat)
  /-- SETTINGS (type 0x04): zero or more parameters, in wire order (§7.2.4). -/
  | settings (params : List Setting)
  /-- PUSH_PROMISE (type 0x05): a push ID and the promised request's encoded field
  section (§7.2.5). -/
  | pushPromise (pushId : Nat) (fieldSection : Bytes)
  /-- GOAWAY (type 0x07): a stream ID (from a server) or push ID (from a client)
  (§7.2.6). -/
  | goaway (id : Nat)
  /-- MAX_PUSH_ID (type 0x0d): the largest push ID the server may use (§7.2.7). -/
  | maxPushId (pushId : Nat)
  /-- A frame of a type this document does not define and that is not a reserved
  HTTP/2 type, including the reserved types 0x1f * N + 0x21. It has no meaning and
  is ignored (§7.2.8, §9). -/
  | unknown (type : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-- The type code a frame is sent with (§7.2). -/
def Frame.type : Frame → Nat
  | .data _ => FrameType.data
  | .headers _ => FrameType.headers
  | .cancelPush _ => FrameType.cancelPush
  | .settings _ => FrameType.settings
  | .pushPromise _ _ => FrameType.pushPromise
  | .goaway _ => FrameType.goaway
  | .maxPushId _ => FrameType.maxPushId
  | .unknown t _ => t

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

/-- A frame as split from a stream: its Type and its Frame Payload, whose length was
given by the Length field (§7.1, Figure 3). -/
structure RawFrame where
  type : Nat
  payload : Bytes
  deriving DecidableEq, Repr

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

/-- Splitting one frame from the front of a stream's bytes (§7.1): Type (i),
Length (i), then exactly Length bytes of payload. `none` means the bytes end inside
the frame. -/
def splitFrame (bs : Bytes) : Option (RawFrame × Bytes) :=
  match decodeVarint bs with
  | none => none
  | some (t, r1) =>
    match decodeVarint r1 with
    | none => none
    | some (len, r2) =>
      if r2.length < len then none else some (⟨t, r2.take len⟩, r2.drop len)

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- Splitting a stream's frame bytes into frames: all complete frames in order, and the
bytes left over that do not make up a complete frame. Each frame takes at least two
bytes, so `fuel = bs.length` is enough (§7.1). -/
def splitFramesAux : Nat → Bytes → List RawFrame × Bytes
  | 0, bs => ([], bs)
  | fuel + 1, bs =>
    match splitFrame bs with
    | none => ([], bs)
    | some (f, rest) =>
      let (fs, left) := splitFramesAux fuel rest
      (f :: fs, left)

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- The frames of a stream's frame bytes and the trailing partial frame, if any (§7.1).
"When a stream terminates cleanly, if the last frame on the stream was truncated,
this MUST be treated as a connection error of type H3_FRAME_ERROR" (§7.1): that is
the case where the second component is not empty at a clean end. -/
def splitFrames (bs : Bytes) : List RawFrame × Bytes := splitFramesAux bs.length bs

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/-- Decoding a payload that must be exactly one variable-length integer (CANCEL_PUSH
§7.2.3, GOAWAY §7.2.6, MAX_PUSH_ID §7.2.7). "A frame payload that contains
additional bytes after the identified fields or a frame payload that terminates
before the end of the identified fields MUST be treated as a connection error of
type H3_FRAME_ERROR" (§7.1). -/
def exactlyOneVarint (p : Bytes) : Option Nat :=
  match decodeVarint p with
  | some (v, []) => some v
  | _ => none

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

/-- Parsing a SETTINGS payload into parameters (§7.2.4, Figure 7): the parameters that
were complete, in order, and whether the payload was exactly a sequence of complete
parameters (§7.1). -/
def settingsParamsAux : Nat → Bytes → List Setting × Bool
  | 0, p => ([], p.isEmpty)
  | _ + 1, [] => ([], true)
  | fuel + 1, p =>
    match decodeVarint p with
    | none => ([], false)
    | some (id, r) =>
      match decodeVarint r with
      | none => ([], false)
      | some (v, r') =>
        let (rest, ok) := settingsParamsAux fuel r'
        (⟨id, v⟩ :: rest, ok)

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

/-- See `settingsParamsAux` (§7.1, §7.2.4). -/
def settingsParams (p : Bytes) : List Setting × Bool := settingsParamsAux p.length p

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

/-- Whether a list has a repeated element, for duplicate identifiers (§7.2.4). -/
def hasDup : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- Where an error applies (§8): a stream error resets or aborts one stream, a
connection error closes the connection. -/
inductive Err where
  | conn (e : H3Error)
  | stream (e : H3Error)
  deriving DecidableEq, Repr

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- Whether an error is a connection error (§8). -/
def Err.isConn : Err → Bool
  | .conn _ => true
  | .stream _ => false

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- An error when a protocol condition holds (§8). -/
def errIf (b : Bool) (e : Err) : List Err := if b then [e] else []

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

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The result of checking one frame's payload by its type alone: its decoded meaning
when its layout is valid, the errors required (`must`) and the errors permitted
(`may`) (§7.1, §7.2, §8). -/
structure PayloadCheck where
  frame : Option Frame
  must : List Err := []
  may : List Err := []
  deriving DecidableEq, Repr

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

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

   Frame types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored (Section 9).  These frames have no semantics, and
   they MAY be sent on any stream where frames are allowed to be sent.
   This enables their use for application-layer padding.  Endpoints MUST
   NOT consider these frames to have any meaning upon receipt.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/-- Payload rules by frame type.

* Reserved HTTP/2 types: H3_FRAME_UNEXPECTED on receipt (§7.2.8).
* DATA, HEADERS: any payload (§7.2.1, §7.2.2).
* CANCEL_PUSH, GOAWAY, MAX_PUSH_ID: exactly one variable-length integer, else
  H3_FRAME_ERROR (§7.1, §7.2.3, §7.2.6, §7.2.7).
* PUSH_PROMISE: a variable-length integer then the field section; a payload that ends
  inside the push ID is H3_FRAME_ERROR (§7.1, §7.2.5).
* SETTINGS: a sequence of complete parameters, else H3_FRAME_ERROR (§7.1, §7.2.4). A
  reserved HTTP/2 identifier requires H3_SETTINGS_ERROR (§7.2.4.1). Identifier 0x00
  is ignored (see `isTableReservedSetting`). A repeated identifier permits it: "A
  receiver MAY treat the presence of duplicate setting identifiers as a connection
  error of type H3_SETTINGS_ERROR" (§7.2.4). Identifiers it does not understand are
  kept in the decoded list and have no effect (§7.2.4, "MUST ignore"; see
  `SettingsValues`). When the layout is broken, the rules above still apply to the
  parameters that were complete before the break.
* Any other type: no meaning, any payload, ignored (§7.2.8, §9). -/
def checkPayload (r : RawFrame) : PayloadCheck :=
  let t := r.type
  let p := r.payload
  if isReservedH2FrameType t then
    { frame := none, must := [.conn .frameUnexpected] }
  else if t == FrameType.data then
    { frame := some (.data p) }
  else if t == FrameType.headers then
    { frame := some (.headers p) }
  else if t == FrameType.cancelPush then
    match exactlyOneVarint p with
    | some v => { frame := some (.cancelPush v) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.settings then
    let (ps, ok) := settingsParams p
    let reservedErr : List Err :=
      if ps.any (fun s => isReservedH2Setting s.id) then [.conn .settingsError] else []
    let mayErr : List Err :=
      (if hasDup (ps.map (·.id)) then [.conn .settingsError] else [])
    if ok then { frame := some (.settings ps), must := reservedErr, may := mayErr }
    else { frame := none, must := .conn .frameError :: reservedErr, may := mayErr }
  else if t == FrameType.pushPromise then
    match decodeVarint p with
    | some (v, fs) => { frame := some (.pushPromise v fs) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.goaway then
    match exactlyOneVarint p with
    | some v => { frame := some (.goaway v) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.maxPushId then
    match exactlyOneVarint p with
    | some v => { frame := some (.maxPushId v) }
    | none => { frame := none, must := [.conn .frameError] }
  else
    { frame := some (.unknown t p) }


end Http3Spec

end
