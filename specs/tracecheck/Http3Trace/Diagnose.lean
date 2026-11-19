import Http3Trace.Relation

namespace Http3Trace

inductive Failure where
  | conflictingStreamFragments
  | controlStreamCount
  | missingRequest
  | streamScope (fromServer : Bool) (streamId : Nat)
  | streamFrames (fromServer : Bool) (streamId : Nat)
deriving DecidableEq, Repr

def failures (ps : List QuicTrace.PacketView) : List Failure :=
  match assemble ps with
  | none => [.conflictingStreamFragments]
  | some ss =>
    (if UniqueControl ss then [] else [.controlStreamCount]) ++
    (if ∃ s ∈ ss, s.id % 4 = 0 then [] else [.missingRequest]) ++
    ss.flatMap fun s =>
      (if StreamScopeOk ss s then [] else [.streamScope s.fromServer s.id]) ++
      (if StreamFramesOk s then [] else [.streamFrames s.fromServer s.id])

end Http3Trace
