import Http3EngineSpec.ProtocolState
import Http3EngineSpec.QpackState

namespace Http3Spec

/-- RFC 9114 section 4.6 permits buffering push-stream data until its
matching PUSH_PROMISE arrives. The absence is an actual history lookup;
unusable or malformed known declarations do not count as unknown promises. -/
def WaitingForPushPromise (connection : ConnState) (push : Nat) : Prop :=
  (connection.promised.find? (fun entry => entry.1 == push)) = none

/-- Ghost wire history for the allowed deferred input. No field list or
message transition is invented while the request method is unknown. -/
structure DeferredPushFrame where
  push : Nat
  raw : RawFrame

/-- A HEADERS payload may be retained before its associated promise.
The message state is unchanged. QPACK's prefix and blocked-stream rules
remain independent requirements at this input boundary. -/
def BufferPushHeaders (connection : ConnState) (push : Nat) (raw : RawFrame)
    (before after : List DeferredPushFrame) : Prop :=
  connection.role = .client ∧ WaitingForPushPromise connection push ∧
    raw.type = FrameType.headers ∧ after = before ++ [⟨push, raw⟩]

#print axioms WaitingForPushPromise
#print axioms BufferPushHeaders

end Http3Spec

namespace Qpack

/-- RFC 9204 section 2.1.2 requires a connection decompression error
whenever the decoder encounters more actually blocked streams than its
advertised limit. This counts distinct stream IDs with a future RIC;
HTTP's independent wait for a PUSH_PROMISE does not count as QPACK blocking. -/
def BlockedLimitError (state : DecoderState) (error : QpackError) : Prop :=
  state.blockedStreams < (blockedStreamIds state.blocked state.table.insertCount).length ∧
    error = dfConnection

#print axioms BlockedLimitError

end Qpack
