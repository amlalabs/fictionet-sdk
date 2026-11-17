import Lake
open Lake DSL

require protoHttp3Spec from "../../../protocols/http3/verification/spec"
require protoQpackSpec from "../../../protocols/qpack/verification/spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package httpThreeSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http3EngineSpec
@[default_target] lean_lib Http3EngineStreaming where
  roots := #[`Http3EngineSpec.Streaming]
@[default_target] lean_lib Http3EngineSatisfiable where
  roots := #[`Http3EngineSpec.Satisfiable]
@[default_target] lean_lib Http3EngineMessages where
  roots := #[`Http3EngineSpec.MessageSending]
@[default_target] lean_lib Http3EngineSections where
  roots := #[`Http3EngineSpec.SectionSize, `Http3EngineSpec.FieldDecode, `Http3EngineSpec.SectionPrefix, `Http3EngineSpec.Sections]

@[default_target] lean_lib Http3EngineProgress where
  roots := #[`Http3EngineSpec.Draining, `Http3EngineSpec.DecodingTable]

@[default_target] lean_lib Http3EngineRefinement where
  roots := #[`Http3EngineSpec.WireParsing, `Http3EngineSpec.QpackRefinement,
    `Http3EngineSpec.MessageRefinement, `Http3EngineSpec.InputRefinement,
    `Http3EngineSpec.QueueEncoding, `Http3EngineSpec.QueueState,
    `Http3EngineSpec.QueueSending, `Http3EngineSpec.QueueLifecycle, `Http3EngineSpec.QueueReceiving,
    `Http3EngineSpec.QueueInvariant, `Http3EngineSpec.MessageReceiving,
    `Http3EngineSpec.ReceivingContext, `Http3EngineSpec.ReceivingTransition,
    `Http3EngineSpec.ParserAdmission, `Http3EngineSpec.FieldRefinement,
    `Http3EngineSpec.ReceivingInvariant, `Http3EngineSpec.ReceivingLifecycle,
    `Http3EngineSpec.ReceivingControl, `Http3EngineSpec.ReceivingInput,
    `Http3EngineSpec.ReceivingSending, `Http3EngineSpec.ReceivingPeers,
    `Http3EngineSpec.ReceivingRun, `Http3EngineSpec.ReceivingHeaders,
    `Http3EngineSpec.AutomaticMessages, `Http3EngineSpec.TransportInput,
    `Http3EngineSpec.ReceivingGrammar, `Http3EngineSpec.ReceivingRequestGrammar,
    `Http3EngineSpec.ReceivingInitial, `Http3EngineSpec.ReceivingRequests,
    `Http3EngineSpec.ReceivingInitialRefinement,
    `Http3EngineSpec.ControlRefinement, `Http3EngineSpec.SettingsRefinement,
    `Http3EngineSpec.ResourceRefinement, `Http3EngineSpec.MalformedRefinement,
    `Http3EngineSpec.FieldFailureRefinement, `Http3EngineSpec.ReceivingFinish,
    `Http3EngineSpec.ControlSettings, `Http3EngineSpec.ReceivingHeadersRefinement,
    `Http3EngineSpec.CriticalRouting, `Http3EngineSpec.CriticalRoutingLifecycle,
    `Http3EngineSpec.CriticalRoutingControl, `Http3EngineSpec.CriticalRoutingInput,
    `Http3EngineSpec.CriticalRoutingSending, `Http3EngineSpec.CriticalRoutingRun,
    `Http3EngineSpec.SettingsState, `Http3EngineSpec.SettingsInput,
    `Http3EngineSpec.SettingsLifecycle, `Http3EngineSpec.SettingsPeers,
    `Http3EngineSpec.SettingsSending, `Http3EngineSpec.SettingsRun,
    `Http3EngineSpec.FieldBodyRefinement, `Http3EngineSpec.QpackInstructionSteps,
    `Http3EngineSpec.PeerOpenRefinement, `Http3EngineSpec.PeerPrefixRefinement,
    `Http3EngineSpec.PeerErrorRefinement, `Http3EngineSpec.PeerAbortRefinement,
    `Http3EngineSpec.BlockedRefinement,
    `Http3EngineSpec.RequiredRefinement,
    `Http3EngineSpec.PrefixState,
    `Http3EngineSpec.PrefixStateLifecycle,
    `Http3EngineSpec.PrefixStateControl,
    `Http3EngineSpec.PrefixStateInput,
    `Http3EngineSpec.PrefixStateSending,
    `Http3EngineSpec.PrefixStateRun,
    `Http3EngineSpec.PeerPushRefinement,
    `Http3EngineSpec.PushBound,
    `Http3EngineSpec.PushBoundLifecycle,
    `Http3EngineSpec.PushBoundInput,
    `Http3EngineSpec.PushBoundPeers,
    `Http3EngineSpec.PushBoundSending,
    `Http3EngineSpec.PushBoundRun,
    `Http3EngineSpec.FieldPrefixRefinement, `Http3EngineSpec.FieldPreparation,
    `Http3EngineSpec.PushHistory,
    `Http3EngineSpec.BlockedInsertion, `Http3EngineSpec.FieldPreparationRules,
    `Http3EngineSpec.PushPreparation, `Http3EngineSpec.PromiseStateRefinement,
    `Http3EngineSpec.DecodedMessageRefinement,
    `Http3EngineSpec.SectionOutcomeRefinement, `Http3EngineSpec.OversizedRefinement,
    `Http3EngineSpec.FrameShape, `Http3EngineSpec.PlacementRefinement,
    `Http3EngineSpec.DecodedHeadersRefinement,
    `Http3EngineSpec.PushSendingRefinement, `Http3EngineSpec.PromiseProtocol,
    `Http3EngineSpec.PromiseRefinement, `Http3EngineSpec.PromiseSnapshot,
    `Http3EngineSpec.PromiseSending,
    `Http3EngineSpec.PushDirection, `Http3EngineSpec.PushDirectionControl,
    `Http3EngineSpec.PushDirectionLifecycle, `Http3EngineSpec.PushDirectionInput,
    `Http3EngineSpec.PushDirectionSending, `Http3EngineSpec.PushDirectionRun,
    `Http3EngineSpec.PushCompletion, `Http3EngineSpec.PushCompletionFields,
    `Http3EngineSpec.PushCompletionInput, `Http3EngineSpec.PushCompletionLifecycle,
    `Http3EngineSpec.PushCompletionPeers, `Http3EngineSpec.PushCompletionSending,
    `Http3EngineSpec.PushCompletionRun, `Http3EngineSpec.PushCompletionProtocol,
    `Http3EngineSpec.ControlDispatchRefinement, `Http3EngineSpec.MessageDispatchRefinement,
    `Http3EngineSpec.FieldRefusalRules, `Http3EngineSpec.FrameSectionSource,
    `Http3EngineSpec.HeadersArrivalRefinement,
    `Http3EngineSpec.DecodedPromiseRefinement, `Http3EngineSpec.PromiseArrivalRefinement,
    `Http3EngineSpec.PushHeadersArrivalRefinement,
    `Http3EngineSpec.FramePayload, `Http3EngineSpec.PromisePlacementRefinement,
    `Http3EngineSpec.MessagePlacementRefinement, `Http3EngineSpec.RepresentationSource,
    `Http3EngineSpec.PushBufferingRules,
    `Http3EngineSpec.PendingState, `Http3EngineSpec.PendingStateControl,
    `Http3EngineSpec.PendingStateLifecycle, `Http3EngineSpec.PendingStateSending,
    `Http3EngineSpec.PendingFrames, `Http3EngineSpec.PendingSections,
    `Http3EngineSpec.PendingStateInput, `Http3EngineSpec.PendingStateRun,
    `Http3EngineSpec.RetainedFrameRefinement, `Http3EngineSpec.ResumeRefinement,
    `Http3EngineSpec.PushContext, `Http3EngineSpec.PushContextUpdates,
    `Http3EngineSpec.PushContextFields, `Http3EngineSpec.PushContextControl,
    `Http3EngineSpec.PushContextInput, `Http3EngineSpec.PushContextFinish,
    `Http3EngineSpec.PushContextLifecycle, `Http3EngineSpec.PushContextPeers,
    `Http3EngineSpec.PushContextSending, `Http3EngineSpec.PushContextRun,
    `Http3EngineSpec.ErrorChoiceRefinement, `Http3EngineSpec.FinishInputRefinement,
    `Http3EngineSpec.ParsedFieldRefinement, `Http3EngineSpec.CompletedSectionRefinement,
    `Http3EngineSpec.RequiredDispatchRefinement, `Http3EngineSpec.AbortDispatchRefinement,
    `Http3EngineSpec.PushDeclarations, `Http3EngineSpec.PushDeclarationsFields,
    `Http3EngineSpec.PushDeclarationsLifecycle, `Http3EngineSpec.PushDeclarationsInput,
    `Http3EngineSpec.PushDeclarationsSending, `Http3EngineSpec.PushDeclarationsRun,
    `Http3EngineSpec.PreparedNames, `Http3EngineSpec.PushMethodRefinement,
    `Http3EngineSpec.ResponseFacts, `Http3EngineSpec.ResponseInvariant,
    `Http3EngineSpec.ResponseLifecycle, `Http3EngineSpec.ResponseControl,
    `Http3EngineSpec.ResponseInput, `Http3EngineSpec.ResponsePeers,
    `Http3EngineSpec.ResponseSending, `Http3EngineSpec.ResponseRun,
    `Http3EngineSpec.ReceiveWindow, `Http3EngineSpec.ReceiveWindowUpdates,
    `Http3EngineSpec.ReceiveWindowFields, `Http3EngineSpec.ReceiveWindowPromise,
    `Http3EngineSpec.ReceiveWindowControl, `Http3EngineSpec.ReceiveWindowLifecycle,
    `Http3EngineSpec.ReceiveWindowInput, `Http3EngineSpec.ReceiveWindowFinish,
    `Http3EngineSpec.ReceiveWindowPeers, `Http3EngineSpec.ReceiveWindowSending,
    `Http3EngineSpec.CancellationRows, `Http3EngineSpec.PushGoaway,
    `Http3EngineSpec.RequestGoaway, `Http3EngineSpec.ReceiveWindowGoaway,
    `Http3EngineSpec.ReceiveWindowRun, `Http3EngineSpec.PushUsabilityRefinement,
    `Http3EngineSpec.PushDeferredRefinement, `Http3EngineSpec.ResponseAdmission,
    `Http3EngineSpec.ProtocolStepLifting, `Http3EngineSpec.WaitingPushRefinement,
    `Http3EngineSpec.StopDispatchRefinement, `Http3EngineSpec.UnknownFrameRefinement]
