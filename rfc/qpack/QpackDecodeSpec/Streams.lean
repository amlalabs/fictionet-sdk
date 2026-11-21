module

public import QpackProtoSpec

@[expose] public section

namespace Qpack

/- RFC 9204 §4.2, verbatim:

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.
-/

/- RFC 9204 §4.2, verbatim:

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

/-- Section 4.2: opening an encoder or decoder stream. Receipt of a second
instance of either type is a connection error of type
H3_STREAM_CREATION_ERROR. The first instance is always allowed, whatever the
settings ("MUST allow its peer to create an encoder stream and a decoder
stream even if the connection's settings prevent their use"). -/
def onCriticalStreamOpened (alreadyOpen : Bool) : Option QpackError :=
  if alreadyOpen then some ⟨.h3StreamCreationError, .connection⟩ else none

/- RFC 9204 §4.2, verbatim:

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.
-/

/-- Section 4.2: closure of an encoder or decoder stream is a connection error
of type H3_CLOSED_CRITICAL_STREAM. The sender MUST NOT close either stream. -/
def onCriticalStreamClosed : QpackError := ⟨.h3ClosedCriticalStream, .connection⟩

/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

/-- Section 4.2: the two QPACK stream types. -/
inductive CriticalStream where
  | encoder
  | decoder
  deriving DecidableEq, Repr

/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

/-- Section 4.2: what an endpoint does to the QPACK streams of a connection.
* `open k`: it initiates its own stream of type `k`.
* `close k`: it closes its own stream of type `k`.
* `requestClose k`: it asks its peer to close the peer's stream of type `k`
  (in HTTP/3 over QUIC, a STOP_SENDING on that stream). -/
inductive StreamAction where
  | open (k : CriticalStream)
  | close (k : CriticalStream)
  | requestClose (k : CriticalStream)
  deriving DecidableEq, Repr

/- RFC 9204 §4.2, verbatim:

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.
-/

/- RFC 9204 §4.2, verbatim:

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.
-/

/-- Section 4.2: the actions an endpoint may take over a whole connection.
"Each endpoint MUST initiate, at most, one encoder stream and, at most, one
decoder stream"; "The sender MUST NOT close either of these streams, and the
receiver MUST NOT request that the sender close either of these streams".
Opening neither stream is allowed ("MAY avoid creating"). -/
def EndpointStreamActionsOk (actions : List StreamAction) : Prop :=
  (∀ k, actions.count (.open k) ≤ 1) ∧
  (∀ k, StreamAction.close k ∉ actions) ∧
  (∀ k, StreamAction.requestClose k ∉ actions)

/-- Section 4.2: one stream of each type is fine; a second encoder stream, a
closure, or a request to close is not. -/
example : EndpointStreamActionsOk [.open .encoder, .open .decoder] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k <;> cases k <;> decide
example : ¬ EndpointStreamActionsOk [.open .encoder, .open .encoder] := by
  rintro ⟨h, _, _⟩; exact absurd (h .encoder) (by decide)
example : ¬ EndpointStreamActionsOk [.open .encoder, .close .encoder] := by
  rintro ⟨_, h, _⟩; exact h .encoder (by decide)
example : ¬ EndpointStreamActionsOk [.requestClose .decoder] := by
  rintro ⟨_, _, h⟩; exact h .decoder (by decide)

end Qpack
