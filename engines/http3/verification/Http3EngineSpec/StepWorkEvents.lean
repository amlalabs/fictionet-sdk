import Http3EngineSpec.StepWorkInput
import Http3EngineSpec.PushPermissionRun
import QpackWork

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Spec done check 5 for the HTTP/3 engine's peer inputs: for every `CoreStep`
class a peer drives, the counted transition returns the step's own successor
and its work is bounded by configuration, the live push state, and the input
bytes of that event, on every state reachable by `Run` from `initial`.

Configuration terms: `rowLimit c` (peer MAX_STREAMS credit and local API
budget, `RowCount.run_rows_bound`), the advertised field-section maximum
`c.fieldMax`, the advertised table capacity, the QPACK codec limits, and
`c.maximumRememberedPushes`, which bounds the client's push grants on every
run (`Refinement.run_push_permissions`).
State terms that configuration does not bound: `pushIds` (live push rows; on
a server only local promises create them, so they count the trusted
application's retained promises) and `outstandingStorage` (local sender
sections, bounded by the engine's provisioned capacity, `Output.Bounded`).
-/

namespace Http3Engine.Work

open Http3Engine.Refinement (PendingState)
open Http3Engine.RowCount (rowLimit)

/-! ## Reachable sizes -/

def decodeBound (c : Config) : Nat := (c.fieldMax + 32) * (tableResolveBound c + 3) / 32 + 1

structure Reach (c : Config) (s : Connection) : Prop where
  valid : ConfigValid c
  rows : s.streamIds.length ≤ rowLimit c
  catalog : Catalog s
  shape : PendingState s
  encode : ∀ i, (applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i).2 ≤
    (settingsValues c.localSettings).table / 5 + 113
  decode : ∀ sec, (decodeWithMaximum c.staticTable s.qpack.decoding sec c.fieldMax).2 ≤ decodeBound c
  permissions : s.pushPermissions.length ≤ c.maximumRememberedPushes

theorem advertised_fieldMax {c : Config} (valid : ConfigValid c) :
    (settingsValues c.localSettings).fields = some c.fieldMax := by
  have present := valid.2.2.2.2.2.2.2.2.2.2.1
  unfold Config.fieldMax
  cases h : (settingsValues c.localSettings).fields with
  | none => exact absurd h present
  | some limit => rfl

theorem reach_of_run {c : Config} {n : Negotiated} {events : List Event} {s : Connection}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) : Reach c s where
  valid := valid
  rows := RowCount.run_rows_bound valid run
  catalog := EncodingState.catalog ((initial_encoding_state c n).run valid run)
  shape := Http3Engine.Refinement.run_pending_state run
  encode := run_encoder_work valid run
  permissions := Http3Engine.Refinement.run_push_permissions run
  decode := by
    intro sec
    have := run_decode_work valid run sec c.fieldMax
    unfold decodeBound
    have split : ((c.fieldMax + 32) * (tableResolveBound c + 3) + 32) / 32 =
        (c.fieldMax + 32) * (tableResolveBound c + 3) / 32 + 1 := by omega
    omega

theorem Reach.sectionDecode {c : Config} {s : Connection} (reach : Reach c s) (f : Frame) :
    sectionDecodeWork c s f c.fieldMax ≤ decodeBound c := by
  unfold sectionDecodeWork
  split
  · exact reach.decode _
  · exact reach.decode _
  · omega

/-! ## Wire work of the ghost inputs -/

/-- SETTINGS parameter parsing (RFC 9114 section 7.2.4): two variable-length
integers of at most eight octets each per parameter. -/
def settingsParamsW : Nat → Bytes → Nat
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, p =>
    20 + match Http3Spec.decodeVarint p with
      | none => 0
      | some (_, r) => match Http3Spec.decodeVarint r with
        | none => 0
        | some (_, r') => settingsParamsW fuel r'

theorem settingsParamsW_bound (fuel : Nat) (p : Bytes) : settingsParamsW fuel p ≤ 21 * fuel + 1 := by
  induction fuel generalizing p with
  | zero => simp [settingsParamsW]
  | succ fuel ih =>
    cases p with
    | nil => simp [settingsParamsW]
    | cons b rest =>
      simp only [settingsParamsW]
      split
      · omega
      · split
        · omega
        · exact Nat.le_trans (Nat.add_le_add_left (ih _) 20) (by omega)

/-- Classifying one complete frame's payload by type (`checkPayload`'s
decoded-frame component): constant work, plus the SETTINGS pass. -/
def payloadWork (raw : Http3Spec.RawFrame) : Nat :=
  if raw.type == Http3Spec.FrameType.settings then settingsParamsW raw.payload.length raw.payload + 20
  else 20

theorem payloadWork_bound (raw : Http3Spec.RawFrame) : payloadWork raw ≤ 21 * raw.payload.length + 21 := by
  unfold payloadWork
  split
  · have := settingsParamsW_bound raw.payload.length raw.payload
    omega
  · omega

/-- The wire work of one complete frame event: classification plus, for a
field section the receiver interprets, the QPACK section reader of
`QpackWork` (RFC 9204 section 4.5) over the section octets. -/
def frameReadWork (limits : Qpack.Limits) (raw : Http3Spec.RawFrame) : Nat :=
  payloadWork raw + Qpack.Work.Streaming.sectionWork limits raw.payload

theorem frameReadWork_bound (limits : Qpack.Limits) (raw : Http3Spec.RawFrame) :
    frameReadWork limits raw ≤
      raw.payload.length * (Qpack.Work.Streaming.perByte limits + 44) + 43 := by
  have parse := payloadWork_bound raw
  have read := Qpack.Work.Streaming.section_bound limits raw.payload
  unfold frameReadWork
  rw [Nat.mul_add] at read ⊢
  omega

/-! ## Per-event work on reachable states -/

/-- The work every peer-input class is bounded by, apart from its own wire
octets: rows, live pushes, client grants, decode and the field maximum. -/
def stateBound (c : Config) (s : Connection) : Nat :=
  27 * rowLimit c + 30 * s.pushIds.length + c.maximumRememberedPushes + decodeBound c +
    2 * c.fieldMax + 100

theorem frame_work {c : Config} {s t : Connection} {id : Nat} {f : Frame}
    {duplicates excess repair : Bool} (reach : Reach c s)
    (step : CoreStep c s (.frame id f duplicates excess repair) t) :
    (receiveFrameW c s id f duplicates excess repair).1 = t ∧
      (receiveFrameW c s id f duplicates excess repair).2 ≤
        stateBound c s + 7 * frameEntries f + settingsEntries f * settingsEntries f := by
  cases step with
  | frame _ raw limits row _ _ _ _ _ _ _ _ _ =>
    refine ⟨receiveFrameW_value _ _ _ _ _ _ _, ?_⟩
    have work := receiveFrameW_work c s id (decodedPeerFrame limits c s row raw) duplicates excess repair
      c.fieldMax (advertised_fieldMax reach.valid) reach.catalog reach.shape
    have decode := reach.sectionDecode (decodedPeerFrame limits c s row raw)
    have rows := reach.rows
    have permissions := reach.permissions
    unfold stateBound
    omega

theorem settingsParamsAux_length (fuel : Nat) (p : Bytes) :
    (Http3Spec.settingsParamsAux fuel p).1.length ≤ fuel := by
  induction fuel generalizing p with
  | zero => simp [Http3Spec.settingsParamsAux]
  | succ fuel ih =>
    cases p with
    | nil => simp [Http3Spec.settingsParamsAux]
    | cons b rest =>
      simp only [Http3Spec.settingsParamsAux]
      split
      · simp
      · split
        · simp
        · rename_i r' _
          have := ih r'
          simp only [List.length_cons]
          omega

/-- A decoded SETTINGS frame carries at most one parameter per payload
octet (each parameter is two variable-length integers). -/
theorem settings_entries_payload (limits : Qpack.Limits) (c : Config) (s : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) :
    settingsEntries (decodedPeerFrame limits c s row raw) ≤ raw.payload.length := by
  have params := settingsParamsAux_length raw.payload.length raw.payload
  have fields : ∀ (f : Frame) (bytes : Bytes), (f matches .headers _ ∨ f matches .pushPromise _ _) →
      settingsEntries ((decodePeerFields limits c s row f bytes).toOption.getD (.data [])) = 0 := by
    intro f bytes kind
    unfold decodePeerFields
    split_ifs
    · split
      · simp [settingsEntries, Except.toOption]
      · rcases f with _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Frame.withSection, settingsEntries, Except.toOption]
    · rcases f with _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [settingsEntries, Except.toOption]
  unfold decodedPeerFrame decodePeerFrame
  split
  · simp [settingsEntries, Except.toOption]
  · split
    · simp [settingsEntries, Except.toOption]
    · simp [settingsEntries, Except.toOption]
    · refine (fields _ _ ?_).trans_le (Nat.zero_le _)
      exact Or.inl rfl
    · simp [settingsEntries, Except.toOption]
    · rename_i settings found
      simp only [Except.toOption, Option.getD_some, settingsEntries]
      unfold Http3Spec.checkPayload at found
      simp only [Http3Spec.settingsParams] at found params
      split_ifs at found <;> (try split at found) <;> (try split at found) <;> simp_all
    · refine (fields _ _ ?_).trans_le (Nat.zero_le _)
      exact Or.inr rfl
    · simp [settingsEntries, Except.toOption]
    · simp [settingsEntries, Except.toOption]
    · simp [settingsEntries, Except.toOption]

/-- Per octet: the optional duplicate-identifier check of a SETTINGS frame
(the `settingsEntries` square in `frame_work`) costs at most the square of
the frame's payload length, so at most the payload length per octet of that
frame. A control stream accepts one SETTINGS frame; a second is a
connection error before the check runs (`controlFrameW`, RFC 9114 section
7.2.4). -/
theorem settings_check_payload (limits : Qpack.Limits) (c : Config) (s : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) :
    settingsEntries (decodedPeerFrame limits c s row raw) * settingsEntries (decodedPeerFrame limits c s row raw) ≤
      raw.payload.length * raw.payload.length :=
  Nat.mul_le_mul (settings_entries_payload limits c s row raw) (settings_entries_payload limits c s row raw)

theorem dataChunk_work {c : Config} {s t : Connection} {id : Nat} {bytes : Bytes} (reach : Reach c s)
    (step : CoreStep c s (.dataChunk id bytes) t) :
    (receiveFrameW c s id (.data bytes) false false false).1 = t ∧
      (receiveFrameW c s id (.data bytes) false false false).2 ≤ stateBound c s := by
  cases step
  refine ⟨receiveFrameW_value _ _ _ _ _ _ _, ?_⟩
  have work := receiveFrameW_work c s id (.data bytes) false false false c.fieldMax
    (advertised_fieldMax reach.valid) reach.catalog reach.shape
  have rows := reach.rows
  have permissions := reach.permissions
  simp only [frameEntries, settingsEntries, sectionDecodeWork] at work
  unfold stateBound
  omega

theorem sectionRequired_work {c : Config} {s t : Connection} {id : Nat} {push : Option Nat}
    {encoded : Nat} (reach : Reach c s) (step : CoreStep c s (.sectionRequired id push encoded) t) :
    (receiveSectionRequiredW c s id push encoded).1 = t ∧
      (receiveSectionRequiredW c s id push encoded).2 ≤ 4 * rowLimit c + 20 := by
  cases step
  refine ⟨receiveSectionRequiredW_value _ _ _ _ _, ?_⟩
  have work := receiveSectionRequiredW_work c s id push encoded reach.catalog reach.shape
  have rows := reach.rows
  have permissions := reach.permissions
  omega

theorem sectionPrefix_work {c : Config} {s t : Connection} {id : Nat} {push : Option Nat}
    {pfx : Qpack.Interface.Prefix} (step : CoreStep c s (.sectionPrefix id push pfx) t) :
    (receiveSectionPrefixW c s id push pfx).1 = t ∧ (receiveSectionPrefixW c s id push pfx).2 ≤ 14 := by
  cases step
  exact ⟨receiveSectionPrefixW_value _ _ _ _ _, receiveSectionPrefixW_work _ _ _ _ _⟩

theorem sectionComplete_work {c : Config} {s t : Connection} {id : Nat} {sec : Section}
    {duplicates excess repair : Bool} (reach : Reach c s)
    (step : CoreStep c s (.sectionComplete id sec duplicates excess repair) t) :
    (receiveSectionCompleteW c s id sec duplicates excess repair).1 = t ∧
      (receiveSectionCompleteW c s id sec duplicates excess repair).2 ≤
        stateBound c s + 2 * sec.lines.length := by
  cases step with
  | sectionComplete _ head limits bytes _ _ _ _ _ _ =>
    refine ⟨receiveSectionCompleteW_value _ _ _ _ _ _ _, ?_⟩
    have work := receiveSectionCompleteW_work c s id (completedPeerSection head limits bytes)
      duplicates excess repair c.fieldMax (advertised_fieldMax reach.valid) reach.catalog reach.shape
    have decode := reach.decode (completedPeerSection head limits bytes)
    have rows := reach.rows
    have permissions := reach.permissions
    unfold stateBound
    omega

theorem sectionTooLarge_work {c : Config} {s t : Connection} {id minimum : Nat}
    (step : CoreStep c s (.sectionTooLarge id minimum) t) :
    (receiveSectionTooLargeW c s id).1 = t ∧ (receiveSectionTooLargeW c s id).2 ≤ 22 := by
  cases step
  exact ⟨receiveSectionTooLargeW_value _ _ _, receiveSectionTooLargeW_work _ _ _⟩

theorem peerOpen_work {c : Config} {s t : Connection} {id : Nat} (step : CoreStep c s (.peerOpen id) t) :
    (peerOpenW c s id).1 = t ∧ (peerOpenW c s id).2 ≤ 29 := by
  cases step
  exact ⟨peerOpenW_value _ _ _, peerOpenW_work _ _ _⟩

theorem prefix_work {c : Config} {s t : Connection} {id kind : Nat} {stop : Bool}
    (step : CoreStep c s (.prefix id kind stop) t) :
    (peerPrefixW c s id kind stop).1 = t ∧ (peerPrefixW c s id kind stop).2 ≤ 8 := by
  cases step
  exact ⟨peerPrefixW_value _ _ _ _ _, peerPrefixW_work _ _ _ _ _⟩

theorem pushId_work {c : Config} {s t : Connection} {id push : Nat} (reach : Reach c s)
    (step : CoreStep c s (.pushId id push) t) :
    (peerPushIdW c s id push).1 = t ∧ (peerPushIdW c s id push).2 ≤ c.maximumRememberedPushes + 36 := by
  cases step
  have := peerPushIdW_work c s id push
  have := reach.permissions
  exact ⟨peerPushIdW_value _ _ _ _, by omega⟩

/-- RFC 9204 sections 3.2.2 and 4.3: Insert With Name Reference, Insert With
Literal Name, Duplicate and Set Dynamic Table Capacity, including the
evictions they force, cost at most a constant plus a fifth of the advertised
table capacity, whatever came before. -/
theorem encoder_work {c : Config} {s t : Connection} {id : Nat} {i : EncoderInstr} (reach : Reach c s)
    (step : CoreStep c s (.encoder id i) t) :
    (receiveEncoderW c s id i).1 = t ∧
      (receiveEncoderW c s id i).2 ≤ (settingsValues c.localSettings).table / 5 + 118 := by
  cases step
  refine ⟨receiveEncoderW_value _ _ _ _, ?_⟩
  have := receiveEncoderW_work c s id i
  have := reach.encode i
  omega

/-- RFC 9204 sections 2.1.4 and 4.4: Section Acknowledgment, Stream
Cancellation and Insert Count Increment scan the outstanding sections a
constant number of times. -/
theorem decoder_work {c : Config} {s t : Connection} {id : Nat} {i : DecoderInstr}
    (step : CoreStep c s (.decoder id i) t) :
    (receiveDecoderW s id i).1 = t ∧
      (receiveDecoderW s id i).2 ≤ 3 * outstandingStorage s.qpack.outstanding + 8 := by
  cases step
  exact ⟨receiveDecoderW_value _ _ _, receiveDecoderW_work _ _ _⟩

theorem malformed_work {c : Config} {s t : Connection} {id : Nat} {fault : Fault}
    (step : CoreStep c s (.malformed id fault) t) :
    ∃ escalate, (faultResultW c s id fault escalate).1 = t ∧ (faultResultW c s id fault escalate).2 ≤ 21 := by
  cases step with
  | malformed _ _ _ escalate _ =>
    exact ⟨escalate, faultResultW_value _ _ _ _ _, faultResultW_work _ _ _ _ _⟩

theorem finish_work {c : Config} {s t : Connection} {id : Nat} (reach : Reach c s)
    (step : CoreStep c s (.finish id) t) :
    (receiveFinishW c s id).1 = t ∧ (receiveFinishW c s id).2 ≤ 40 := by
  cases step
  exact ⟨receiveFinishW_value _ _ _, receiveFinishW_work _ _ _ reach.shape⟩

theorem reset_work {c : Config} {s t : Connection} {id : Nat} {error : Error}
    (step : CoreStep c s (.reset id error) t) :
    (receiveResetW c s id error).1 = t ∧ (receiveResetW c s id error).2 ≤ 36 := by
  cases step
  exact ⟨receiveResetW_value _ _ _ _, receiveResetW_work _ _ _ _⟩

theorem stop_work {c : Config} {s t : Connection} {id : Nat} {error : Error}
    (step : CoreStep c s (.stop id error) t) :
    (receiveStopW c s id error).1 = t ∧ (receiveStopW c s id error).2 ≤ 40 := by
  cases step
  exact ⟨receiveStopW_value _ _ _ _, receiveStopW_work _ _ _ _⟩

/-- RFC 9114 sections 6.2, 7.2.8 and 10.5: unknown input is counted at
receipt, without retention; one comparison. -/
theorem unknownData_work {c : Config} {s t : Connection} {id : Nat} {bytes : Bytes}
    (step : CoreStep c s (.unknownData id bytes) t) :
    (receiveUnknownW c s bytes.length).1 = t ∧ (receiveUnknownW c s bytes.length).2 ≤ 6 := by
  cases step
  exact ⟨receiveUnknownW_value _ _ _, receiveUnknownW_work _ _ _⟩

theorem resume_work {c : Config} {s t : Connection} {id : Nat} {duplicates excess repair : Bool}
    (reach : Reach c s) (step : CoreStep c s (.resume id duplicates excess repair) t) :
    (resumeW c s id duplicates excess repair).1 = t ∧
      (resumeW c s id duplicates excess repair).2 ≤ stateBound c s := by
  cases step
  refine ⟨resumeW_value _ _ _ _ _ _, ?_⟩
  have := resumeW_work c s id duplicates excess repair c.fieldMax
    (advertised_fieldMax reach.valid) reach.catalog reach.shape
  have decode : pendingDecode c s id c.fieldMax ≤ decodeBound c := by
    unfold pendingDecode
    split
    · exact reach.sectionDecode _
    · omega
  have := reach.rows
  have := reach.permissions
  unfold stateBound
  omega

/-! ## Entries carried by a decoded frame -/

theorem readRepsAux_length (lim : Qpack.Limits) (fuel : Nat) (bytes : Bytes) (reps : List Rep)
    (read : Qpack.Interface.readRepsAux lim fuel bytes = .ok reps) : reps.length ≤ fuel := by
  induction fuel generalizing bytes reps with
  | zero =>
    cases bytes with
    | nil => simp [Qpack.Interface.readRepsAux] at read; subst read; simp
    | cons b rest => simp [Qpack.Interface.readRepsAux] at read
  | succ fuel ih =>
    cases bytes with
    | nil => simp [Qpack.Interface.readRepsAux] at read; subst read; simp
    | cons b rest =>
      simp only [Qpack.Interface.readRepsAux] at read
      split at read
      · cases read
      · split at read
        · cases read
        · rename_i _ tail _ parsed
          cases read
          have := ih _ _ parsed
          simp only [List.length_cons]
          omega

end Http3Engine.Work

end

#print axioms Http3Engine.Work.reach_of_run
#print axioms Http3Engine.Work.frameReadWork_bound
#print axioms Http3Engine.Work.frame_work
#print axioms Http3Engine.Work.encoder_work
#print axioms Http3Engine.Work.decoder_work
#print axioms Http3Engine.Work.resume_work
#print axioms Http3Engine.Work.settings_entries_payload
#print axioms Http3Engine.Work.settings_check_payload
