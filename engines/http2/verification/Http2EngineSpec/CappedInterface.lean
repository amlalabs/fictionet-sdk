import Http2EngineSpec.Capped

/-!
# The interface's own functions commute with the cap

The parts of `Interface` that read or rebuild the connection around a
kernel step: classification, the frame-to-input map, retirement (`sweep`),
the budgets (`fits`), the content store, the reply queue, the audit notice,
and the overload failure. Each reads a capped state as the uncapped one,
or gives the capped result. The kernel step itself is in `CappedKernel.lean`;
the two meet in `CappedAdvance.lean`.
-/

namespace Http2Spec.Capped

open Http2Spec Http2Spec.Interface

/-- An interface state with every record capped. -/
def capState (s : Interface.State) : Interface.State := { s with engine := capConn s.engine }

@[simp] theorem capState_engine (s : Interface.State) : (capState s).engine = capConn s.engine := rfl
@[simp] theorem capState_wire (s : Interface.State) : (capState s).wire = s.wire := rfl
@[simp] theorem capState_events (s : Interface.State) : (capState s).events = s.events := rfl
@[simp] theorem capState_processFields (s : Interface.State) :
    (capState s).processFields = s.processFields := rfl
@[simp] theorem capState_fragments (s : Interface.State) : (capState s).fragments = s.fragments := rfl
@[simp] theorem capState_content (s : Interface.State) : (capState s).content = s.content := rfl
@[simp] theorem capState_prefaceDrained (s : Interface.State) :
    (capState s).prefaceDrained = s.prefaceDrained := rfl
@[simp] theorem capState_authorities (s : Interface.State) : (capState s).authorities = s.authorities := rfl
@[simp] theorem capState_outputLimit (s : Interface.State) : (capState s).outputLimit = s.outputLimit := rfl
@[simp] theorem capState_blockLimit (s : Interface.State) : (capState s).blockLimit = s.blockLimit := rfl
@[simp] theorem capState_streamLimit (s : Interface.State) : (capState s).streamLimit = s.streamLimit := rfl
@[simp] theorem capState_receiveLimit (s : Interface.State) : (capState s).receiveLimit = s.receiveLimit := rfl
@[simp] theorem capState_outputByteLimit (s : Interface.State) :
    (capState s).outputByteLimit = s.outputByteLimit := rfl

/-! ## Readers -/

@[simp] theorem sectionSite_capConn (c : Connection) (sending : Bool) (id : Nat) (promise : Bool) :
    sectionSite (capConn c) sending id promise = sectionSite c sending id promise := by
  simp only [sectionSite, lookup_capConn, capRec_sendPhase, capRec_recvPhase, capConn_role]
  all_goals rfl

@[simp] theorem classify_capConn (c : Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (fs : List Field) : classify (capConn c) sending id promise fs = classify c sending id promise fs := by
  simp only [classify, sectionSite_capConn]

@[simp] theorem received_capConn (c : Connection) (f : Frame) (d : Option (List Field)) :
    received (capConn c) f d = received c f d := by
  cases f <;> simp only [received, classify_capConn, capConn_block]

@[simp] theorem validPromise_capState (s : Interface.State) (fs : List Field) :
    validPromise (capState s) fs = validPromise s fs := rfl

@[simp] theorem reservedCount_capConn (c : Connection) : reservedCount (capConn c) = reservedCount c := by
  simp only [reservedCount, capConn_keys, capConn_remoteHigh, lookup_capConn, capRec_state]

@[simp] theorem receiveLimits_capConn (c : Connection) :
    ReceiveLimits (capConn c) = ReceiveLimits c := rfl

@[simp] theorem stored_capConn (c : Connection) : stored (capConn c) = stored c := by
  simp only [stored, capConn_keys, capConn_localHigh, capConn_remoteHigh, capConn_streams,
    capRec_bne_empty]

@[simp] theorem retirable_capState (s : Interface.State) (id : Nat) :
    retirable (capState s) id = retirable s id := by
  simp only [retirable, capState_engine, capConn_streams, capRec_state, capRec_failed,
    capRec_closedDelivered, capRec_resetAt, capRec_peerSaw, capRec_closedAt, local_capConn,
    capConn_localHigh, capConn_remoteHigh, capConn_transportClosed, capConn_failure,
    capConn_settingsAcked, capConn_rtt, capConn_now, capConn_block, capState_wire,
    capState_events, capState_processFields, capState_fragments, capState_content, Seen]
  all_goals rfl

/-! ## Retirement and the budgets -/

theorem sweep_capState (s : Interface.State) : sweep (capState s) = capState (sweep s) := by
  have hch : (capStreams s.engine.streams).change
        (fun id stream => if retirable s id then {} else stream) =
      capStreams (s.engine.streams.change
        (fun id stream => if retirable s id then {} else stream)) :=
    capStreams_change _ _ _ (by intro id st; split <;> rfl)
  unfold sweep
  simp only [retirable_capState, capState_engine, capState_content]
  rw [show (capConn s.engine).streams = capStreams s.engine.streams from rfl, hch]
  rfl

theorem fits_capState (s t : Interface.State) : fits (capState s) (capState t) = fits s t := by
  simp only [fits, descriptorsFit, resourceFits, outputWork, queuedBytes, receiveReservation,
    contentBytes, capState_engine, capState_wire, capState_events, capState_processFields,
    capState_fragments, capState_content, capState_outputLimit, capState_streamLimit,
    capState_blockLimit, capState_outputByteLimit, capState_receiveLimit, stored_capConn,
    capConn_localHigh, capConn_remoteHigh, capConn_recvWindow]
  all_goals rfl

/-! ## Rebuilding the state around a kernel step -/

theorem contentAfter_capState (s : Interface.State) (input : Interface.Input) (next : Connection) :
    contentAfter (capState s) input (capConn next) = contentAfter s input next := by
  unfold contentAfter
  simp only [capConn_streams, capRec_received, capRec_failed, capRec_delivered, lookup_capConn,
    capState_engine, capState_content]
  all_goals rfl

@[simp] theorem enqueue_capState (s : Interface.State) (input : Interface.Input) (c' : Connection)
    (new : List Transmission) :
    enqueue (capState s) input (capConn c') new = enqueue s input c' new := rfl

@[simp] theorem notice_capState (s : Interface.State) (input : Interface.Input) (e : Event) :
    notice (capState s) input e = notice s input e := rfl

@[simp] theorem headerRange_capState (s : Interface.State) (input : Interface.Input) :
    headerRange (capState s) input = headerRange s input := rfl

theorem rejectedHead_capState (s base : Interface.State) (input : Interface.Input) :
    rejectedHead (capState s) (capState base) input = rejectedHead s base input := by
  unfold rejectedHead
  simp only [headerRange_capState, capState_engine, capConn_transportClosed, capConn_failure,
    capState_events]
  rfl

@[simp] theorem writtenStamps_capState (s : Interface.State) (c : Connection) :
    writtenStamps (capState s) (capConn c) = writtenStamps s c := rfl

theorem stampWritten_capState (s : Interface.State) (c : Connection) :
    stampWritten (capState s) (capConn c) = capConn (stampWritten s c) := rfl

theorem overflowed_capState (s : Interface.State) (rejected : Option (Nat × Nat)) :
    overflowed (capState s) rejected = capState (overflowed s rejected) := by
  unfold overflowed
  simp only [capState_engine, fail_capConn, capOut]
  rfl

end Http2Spec.Capped
