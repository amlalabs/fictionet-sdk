import Http3EngineSpec.FrameProtocolRefinement
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.CompletedProtocolRefinement
import Http3EngineSpec.ResumeProtocolRefinement
import Http3EngineSpec.RequiredProtocolRefinement
import Http3EngineSpec.OpenProtocolRefinement
import Http3EngineSpec.PrefixProtocolRefinement
import Http3EngineSpec.PushIdProtocolRefinement
import Http3EngineSpec.QpackInstructionSteps
import Http3EngineSpec.AbortDispatchRefinement
import Http3EngineSpec.StopProtocolRefinement
import Http3EngineSpec.MalformedProtocolRefinement
import Http3EngineSpec.TransportInput

namespace Http3Engine.Refinement

/-- The semantic interpretation selected by peer-input dispatch, before
optional response/error alternatives and wire-code choices. The alternatives
retain concrete effects and protocol verdicts; this relation contains no
engine `CoreStep` premise. Other events are local/provider bookkeeping and
are covered separately by output and shared-message obligations. -/
def PeerDispatchRefines (c : Config) (state : Connection) (event : Event) (next : Connection) : Prop :=
  match event with
  | .peerOpen id => OpenProtocolRefines c state id next
  | .prefix id kind stop => PrefixProtocolRefines c state id kind stop next
  | .pushId id push => PushIdProtocolRefines c state id push next
  | .frame id frame _ excess recover => ∃ row raw limits,
      state.streams id = some row ∧
      (∃ bytes, Http3Spec.splitFrame bytes = some (raw, [])) ∧
      decodePeerFrame limits c state row raw = .ok frame ∧
      FrameProtocolRefines limits c state id row raw excess recover false frame next
  | .dataChunk id bytes => ∃ row, state.streams id = some row ∧
      FrameProtocolRefines Qpack.floorLimits c state id row ⟨Http3Spec.FrameType.data, bytes⟩
        false false false (.data bytes) next
  | .sectionRequired id push encoded => RequiredProtocolRefines c state id push encoded next
  | .sectionPrefix id push pfx => ∃ row count,
      state.streams id = some row ∧ row.pending = [.required count] ∧
      Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        count.arrival count.encoded = some count.required ∧
      PrefixReceptionRefines state id row count push pfx next
  | .sectionComplete id sec _ excess recover => ∃ limits body,
      Qpack.Interface.readReps limits body = .ok sec.lines ∧
      CompletedProtocolRefines limits body c state id sec excess recover false next
  | .sectionTooLarge id minimum => ∃ limits bytes lines row head,
      VarInt bytes.length ∧ Qpack.Interface.readReps limits bytes = .ok lines ∧
      minimum = Http3Spec.fieldPrefixMinimum lines ∧
      Http3Spec.msgErr ∈ Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits bytes ∧
      state.streams id = some row ∧ row.receivingOpen = true ∧ row.pending = [.started head] ∧
      next = oversizedHeaders c state id row
  | .encoder _ instruction => EncoderInstructionRefines c state instruction next
  | .decoder _ instruction => DecoderInstructionRefines state instruction next
  | .malformed id fault => ReceivingSource state id ∧ FaultParsed fault ∧
      MalformedProtocolRefines c state id fault next
  | .finish id => FinishInputProtocolRefines c state id false next
  | .reset id error => ResetReceptionRefines c state id error next
  | .stop id error => StopInputProtocolRefines c state id error next
  | .unknownData id bytes => ∃ row, state.streams id = some row ∧ row.kind = .ignored ∧
      UnknownDataOutcome c state next bytes.length
  | .resume id _ excess recover => ResumeProtocolRefines c state id excess recover false next
  | _ => True

theorem run_core_peer_dispatch_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state next : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events state)
    (step : CoreStep c state event next) : PeerDispatchRefines c state event next := by
  classical
  cases step <;> try trivial
  case peerOpen id provider fresh credit => exact peer_open_protocol_refines c state id provider fresh
  case «prefix» id kind stop wire source => exact peer_prefix_protocol_refines c state id kind stop source
  case pushId id push wire source => exact run_push_id_protocol_refines configuration execution id push wire source
  case frame id raw limits row duplicates excess recover found source typeBound lengthBound decoded ready =>
    have parsed : decodePeerFrame limits c state row raw = .ok (decodedPeerFrame limits c state row raw) := by
      cases result : decodePeerFrame limits c state row raw with
      | error fault => simp [result, Except.toOption] at decoded
      | ok frame => simp [decodedPeerFrame, result, Except.toOption]
    refine ⟨row, raw, limits, found, ?_, parsed, ?_⟩
    · have typeFits : raw.type < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at typeBound; omega
      have lengthFits : raw.payload.length < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at lengthBound; omega
      exact ⟨_, by simpa only [List.append_nil] using Http3Spec.raw_frame_reads raw typeFits lengthFits []⟩
    · exact run_frame_protocol_refines configuration negotiation execution id row raw limits _
        duplicates excess recover false found source typeBound parsed ready
  case dataChunk id bytes lengthBound source ready =>
    obtain ⟨row, found, framed⟩ := source
    refine ⟨row, found, ?_⟩
    apply run_frame_protocol_refines configuration negotiation execution id row
      ⟨Http3Spec.FrameType.data, bytes⟩ Qpack.floorLimits (.data bytes)
      false false false false found framed
    · unfold VarInt Http3Spec.FrameType.data
      exact Nat.zero_le _
    · simp [decodePeerFrame, Http3Spec.checkPayload, Http3Spec.FrameType.data,
        Http3Spec.isReservedH2FrameType]
    · exact ready
  case sectionRequired id push encoded bounded source ready =>
    exact run_required_protocol_refines configuration execution id push encoded source bounded
  case sectionPrefix id push pfx bounded ready => exact run_receive_prefix_refines execution ready
  case sectionComplete id head limits bytes duplicates excess recover bounded decoded ready =>
    have parsed := completed_section_body (head := head) decoded
    exact ⟨limits, bytes, parsed, run_completed_protocol_refines configuration execution
      id _ limits bytes duplicates excess recover false ready parsed⟩
  case sectionTooLarge id limits bytes lines bounded parsed ready =>
    obtain ⟨large, row, head, found, live, pending⟩ := ready
    have advertised : (settingsValues c.localSettings).fields = some c.fieldMax := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, present, _⟩ := configuration
      cases found : (settingsValues c.localSettings).fields with
      | none => exact False.elim (present found)
      | some maximum => simp [Config.fieldMax, found]
    refine ⟨limits, bytes, lines, row, head, bounded, parsed, rfl, ?_, found, live, pending, ?_⟩
    · simp [Http3Spec.fieldPrefixErrors, advertised, parsed, prefix_minimum_shared, large, Http3Spec.errIf]
    · simp [receiveSectionTooLarge, found]
  case encoder id instruction source => exact run_encoder_instruction_refines configuration execution id instruction source
  case decoder id instruction source => exact run_decoder_instruction_refines execution id instruction source
  case malformed id fault valid escalate source =>
    exact ⟨source, codec_fault_parsed valid,
      run_malformed_protocol_refines configuration execution id fault escalate valid source⟩
  case finish id provider direction => exact run_finish_input_protocol_refines configuration execution id false
  case reset id error provider wire direction => exact receive_reset_refines c state id error
  case stop id error provider wire direction => exact run_stop_protocol_refines execution id error direction
  case ignored id bytes valid _ =>
    obtain ⟨row, found, ignored⟩ := valid
    exact ⟨row, found, ignored, receiveUnknown_outcome c state bytes.length⟩
  case resume id duplicates excess recover => exact run_resume_protocol_refines configuration execution id duplicates excess recover false

#print axioms run_core_peer_dispatch_refines

end Http3Engine.Refinement
