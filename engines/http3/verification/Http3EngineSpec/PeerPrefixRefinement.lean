import Http3EngineSpec

namespace Http3Engine.Refinement

theorem peerPrefix_control_new (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (empty : state.peerControl = none) (control : connection.peerControlOpened = false) :
    peerPrefix c state id 0 stop =
      { putStream state id { row with kind := .control } with peerControl := some id } ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 0)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 0)).next =
      ({ connection with peerControlOpened := true }, .control false) := by
  simp [peerPrefix, found, kindPrefix, empty, Http3Spec.streamStep, Http3Spec.StreamType.control,
    control, Http3Spec.errIf]

theorem peerPrefix_control_duplicate (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (occupied : state.peerControl ≠ none) (control : connection.peerControlOpened = true) :
    peerPrefix c state id 0 stop = connectionError state .streamCreation ∧
    Http3Spec.Err.conn .streamCreationError ∈
      (Http3Spec.streamStep connection .awaitingType (.streamType 0)).must := by
  simp [peerPrefix, found, kindPrefix, occupied, Http3Spec.streamStep, Http3Spec.StreamType.control,
    control, Http3Spec.errIf]

theorem peerPrefix_push_client (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (client : c.role = .client) (role : connection.role = .client) :
    peerPrefix c state id 1 stop = putStream state id { row with kind := .pushPrefix } ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 1)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 1)).next = (connection, .awaitingPushId) := by
  simp [peerPrefix, found, kindPrefix, client, Http3Spec.streamStep, Http3Spec.StreamType.control,
    Http3Spec.StreamType.push, role]

theorem peerPrefix_push_server (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (server : c.role = .server) (role : connection.role = .server) :
    peerPrefix c state id 1 stop = connectionError state .streamCreation ∧
    Http3Spec.Err.conn .streamCreationError ∈
      (Http3Spec.streamStep connection .awaitingType (.streamType 1)).must := by
  simp [peerPrefix, found, kindPrefix, server, Http3Spec.streamStep, Http3Spec.StreamType.control,
    Http3Spec.StreamType.push, role]

theorem peerPrefix_encoder_new (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (empty : state.peerEncoder = none) :
    peerPrefix c state id 2 stop =
      { putStream state id { row with kind := .encoder } with peerEncoder := some id } ∧
    Qpack.onCriticalStreamOpened state.peerEncoder.isSome = none ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 2)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 2)).next = (connection, .qpack) := by
  simp [peerPrefix, found, kindPrefix, empty, Qpack.onCriticalStreamOpened, Http3Spec.streamStep,
    Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder]

theorem peerPrefix_decoder_new (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (empty : state.peerDecoder = none) :
    peerPrefix c state id 3 stop =
      { putStream state id { row with kind := .decoder } with peerDecoder := some id } ∧
    Qpack.onCriticalStreamOpened state.peerDecoder.isSome = none ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 3)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType 3)).next = (connection, .qpack) := by
  simp [peerPrefix, found, kindPrefix, empty, Qpack.onCriticalStreamOpened, Http3Spec.streamStep,
    Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder,
    Http3Spec.StreamType.qpackDecoder]

theorem peerPrefix_encoder_duplicate (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (occupied : state.peerEncoder ≠ none) :
    peerPrefix c state id 2 stop = connectionError state .streamCreation ∧
    Qpack.onCriticalStreamOpened state.peerEncoder.isSome =
      some ⟨.h3StreamCreationError, .connection⟩ := by
  cases opened : state.peerEncoder with
  | none => exact False.elim (occupied opened)
  | some old => simp [peerPrefix, found, kindPrefix, Qpack.onCriticalStreamOpened, opened]

theorem peerPrefix_decoder_duplicate (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (stop : Bool) (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (occupied : state.peerDecoder ≠ none) :
    peerPrefix c state id 3 stop = connectionError state .streamCreation ∧
    Qpack.onCriticalStreamOpened state.peerDecoder.isSome =
      some ⟨.h3StreamCreationError, .connection⟩ := by
  cases opened : state.peerDecoder with
  | none => exact False.elim (occupied opened)
  | some old => simp [peerPrefix, found, kindPrefix, Qpack.onCriticalStreamOpened, opened]

theorem peerPrefix_unknown (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (kind : Nat) (stop : Bool) (connection : Http3Spec.ConnState)
    (found : state.streams id = some row) (kindPrefix : row.kind = .prefix)
    (unknown : kind ≠ 0 ∧ kind ≠ 1 ∧ kind ≠ 2 ∧ kind ≠ 3) :
    peerPrefix c state id kind stop = emit (putStream state id { row with kind := .ignored })
      (if stop then [.stop id .streamCreation] else []) [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType kind)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType kind)).abortOk = true ∧
    (Http3Spec.streamStep connection .awaitingType (.streamType kind)).next = (connection, .discarded) := by
  constructor
  · simp only [peerPrefix, found, kindPrefix, ne_eq, not_true_eq_false, ite_false]
    split <;> simp_all
  · simp [Http3Spec.streamStep, Http3Spec.StreamType.control, Http3Spec.StreamType.push,
      Http3Spec.StreamType.qpackEncoder, Http3Spec.StreamType.qpackDecoder,
      unknown.1, unknown.2.1, unknown.2.2.1, unknown.2.2.2]

#print axioms peerPrefix_control_new
#print axioms peerPrefix_control_duplicate
#print axioms peerPrefix_push_client
#print axioms peerPrefix_push_server
#print axioms peerPrefix_encoder_new
#print axioms peerPrefix_decoder_new
#print axioms peerPrefix_encoder_duplicate
#print axioms peerPrefix_decoder_duplicate
#print axioms peerPrefix_unknown

end Http3Engine.Refinement
