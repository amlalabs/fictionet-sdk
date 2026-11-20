import Http3EngineSpec.PeerPrefixRefinement
import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.InputRefinement

namespace Http3Engine.Refinement

open Classical

/-- The peer's already-opened control stream is the history consulted by
the stream-type rule. The separate QPACK critical-stream rule owns its two
unique stream identities. -/
noncomputable def prefixSnapshot (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { promiseSnapshot c state with peerControlOpened := state.peerControl.isSome }

noncomputable def prefixVerdict (c : Config) (state : Connection) (kind : Nat) : Http3Spec.Verdict :=
  Http3Spec.step (prefixSnapshot c state) .awaitingType (.streamType kind)

inductive PrefixProtocolRefines (c : Config) (state : Connection) (id kind : Nat)
    (stop : Bool) : Connection → Prop where
  | error (allowed : Http3Spec.Allowed (prefixVerdict c state kind) (.connError .streamCreationError)) :
      PrefixProtocolRefines c state id kind stop (connectionError state .streamCreation)
  | qpackDuplicate (encoder : Bool)
      (type : kind = if encoder then 2 else 3)
      (required : Qpack.onCriticalStreamOpened
        (if encoder then state.peerEncoder.isSome else state.peerDecoder.isSome) =
        some ⟨.h3StreamCreationError, .connection⟩) :
      PrefixProtocolRefines c state id kind stop (connectionError state .streamCreation)
  | control (row : Stream) (found : state.streams id = some row) (type : kind = 0)
      (allowed : Http3Spec.Allowed (prefixVerdict c state kind) .ok) :
      PrefixProtocolRefines c state id kind stop
        { putStream state id { row with kind := .control } with peerControl := some id }
  | push (row : Stream) (found : state.streams id = some row) (type : kind = 1)
      (allowed : Http3Spec.Allowed (prefixVerdict c state kind) .ok) :
      PrefixProtocolRefines c state id kind stop (putStream state id { row with kind := .pushPrefix })
  | encoder (row : Stream) (found : state.streams id = some row) (type : kind = 2)
      (unique : Qpack.onCriticalStreamOpened state.peerEncoder.isSome = none)
      (allowed : Http3Spec.Allowed (prefixVerdict c state kind) .ok) :
      PrefixProtocolRefines c state id kind stop
        { putStream state id { row with kind := .encoder } with peerEncoder := some id }
  | decoder (row : Stream) (found : state.streams id = some row) (type : kind = 3)
      (unique : Qpack.onCriticalStreamOpened state.peerDecoder.isSome = none)
      (allowed : Http3Spec.Allowed (prefixVerdict c state kind) .ok) :
      PrefixProtocolRefines c state id kind stop
        { putStream state id { row with kind := .decoder } with peerDecoder := some id }
  | unknown (row : Stream) (found : state.streams id = some row)
      (allowed : Http3Spec.Allowed (prefixVerdict c state kind)
        (if stop then .abortReading Error.streamCreation.code else .ok)) :
      PrefixProtocolRefines c state id kind stop
        (emit (putStream state id { row with kind := .ignored })
          (if stop then [.stop id .streamCreation] else []) [])

theorem peer_prefix_protocol_refines (c : Config) (state : Connection) (id kind : Nat) (stop : Bool)
    (source : ParserSource state id .prefix) :
    PrefixProtocolRefines c state id kind stop (peerPrefix c state id kind stop) := by
  obtain ⟨row, found, _, prefixKind⟩ := source
  have expansion : prefixVerdict c state kind = Http3Spec.checkedStreamStep
      (prefixSnapshot c state) .awaitingType (.streamType kind) := by
    exact Http3Spec.step_checked_stream _ _ _ trivial
  have noneOf {value : Option Nat} (empty : ¬ value ≠ none) : value = none := not_not.mp empty
  unfold peerPrefix
  simp only [found, prefixKind, ne_eq, not_true_eq_false, ite_false]
  split
  · split
    · apply PrefixProtocolRefines.error
      rw [expansion]
      apply Http3Spec.checked_stream_connection
      simp_all [prefixSnapshot, Http3Spec.streamStep, Http3Spec.StreamType.control,
        Http3Spec.errIf, Http3Spec.Allowed, Option.isSome_iff_ne_none]
    · rename_i empty
      apply PrefixProtocolRefines.control row found rfl
      rw [expansion]
      simp [Http3Spec.checkedStreamStep, Http3Spec.checkPushResult, Http3Spec.streamStep,
        Http3Spec.StreamType.control, prefixSnapshot, noneOf empty, Http3Spec.errIf, Http3Spec.Allowed]
  · split
    · apply PrefixProtocolRefines.error
      rw [expansion]
      apply Http3Spec.checked_stream_connection
      simp_all [Http3Spec.streamStep, prefixSnapshot, promiseSnapshot, Http3Spec.StreamType.control,
        Http3Spec.StreamType.push, Http3Spec.Allowed]
    · rename_i notServer
      have client : c.role = .client := by cases role : c.role <;> simp_all
      apply PrefixProtocolRefines.push row found rfl
      rw [expansion]
      simp [Http3Spec.checkedStreamStep, Http3Spec.checkPushResult, Http3Spec.streamStep,
        Http3Spec.StreamType.control, Http3Spec.StreamType.push, prefixSnapshot, promiseSnapshot,
        client, Http3Spec.Allowed]
  · split
    · rename_i occupied
      exact PrefixProtocolRefines.qpackDuplicate true rfl
        (by simp [Qpack.onCriticalStreamOpened, Option.isSome_iff_ne_none.mpr occupied])
    · rename_i empty
      apply PrefixProtocolRefines.encoder row found rfl
      · simp [Qpack.onCriticalStreamOpened, noneOf empty]
      · rw [expansion]
        simp [Http3Spec.checkedStreamStep, Http3Spec.checkPushResult, Http3Spec.streamStep,
          Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder,
          Http3Spec.Allowed]
  · split
    · rename_i occupied
      exact PrefixProtocolRefines.qpackDuplicate false rfl
        (by simp [Qpack.onCriticalStreamOpened, Option.isSome_iff_ne_none.mpr occupied])
    · rename_i empty
      apply PrefixProtocolRefines.decoder row found rfl
      · simp [Qpack.onCriticalStreamOpened, noneOf empty]
      · rw [expansion]
        simp [Http3Spec.checkedStreamStep, Http3Spec.checkPushResult, Http3Spec.streamStep,
          Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder,
          Http3Spec.StreamType.qpackDecoder, Http3Spec.Allowed]
  · rename_i notControl notPush notEncoder notDecoder
    apply PrefixProtocolRefines.unknown row found
    rw [expansion]
    cases stop <;>
      simp_all [Http3Spec.checkedStreamStep, Http3Spec.checkPushResult, Http3Spec.streamStep,
        Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder,
        Http3Spec.StreamType.qpackDecoder, Http3Spec.Allowed, Error.code, Http3Spec.knownErrorCode,
        Http3Spec.CanSendCode, Http3Spec.H3Error.code, Http3Spec.H3Error.all, Http3Spec.varintMax, Wire.Varint.max]

theorem prefix_input_protocol_refines (c : Config) (state : Connection) (id kind : Nat) (stop : Bool)
    (wire : VarInt kind) (source : ParserSource state id .prefix) :
    (∃ bytes, Http3Spec.decodeVarint bytes = some (kind, [])) ∧
      PrefixProtocolRefines c state id kind stop (peerPrefix c state id kind stop) :=
  ⟨varint_input wire, peer_prefix_protocol_refines c state id kind stop source⟩

/-- RFC 9114 section 6.2: when the engine aborts reading a stream of unknown
type (`PrefixProtocolRefines.unknown` with `stop`), its code is the
recommended H3_STREAM_CREATION_ERROR. -/
theorem unknown_abort_code_recommended :
    Http3Spec.UnknownStreamAbortCode Error.streamCreation.code :=
  Or.inl (by decide)

#print axioms unknown_abort_code_recommended
#print axioms peer_prefix_protocol_refines
#print axioms prefix_input_protocol_refines

end Http3Engine.Refinement
