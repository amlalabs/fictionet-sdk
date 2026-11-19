import Http3EngineSpec
import Http3EngineSpec.SatisfiableCodec
import Http3EngineSpec.Draining

/-!
Commands crossing the HTTP/3 boundary have protocol octets and legal
transport operands. RFC 9114 sections 6 and 7; RFC 9204 sections 4.3 to 4.5;
RFC 9000 sections 2.1, 16, 19.4, 19.5 and 19.19.
-/

namespace Http3Engine

/-- RFC 9204 sections 4.4.1 and 4.4.2 name actual QUIC streams;
section 4.4.3 forbids a zero Insert Count Increment. -/
def DecoderOperands : DecoderInstr → Prop
  | .sectionAck stream | .streamCancel stream => ProviderStreamId stream
  | .insertCountIncrement amount => 0 < amount

/-- Numeric domains of the QUIC operations, distinct from the HTTP and
QPACK byte encodings. Epochs and opening tickets are local correlation names. -/
def LowerOperands : Lower → Prop
  | .requestOpen request => request.epoch < Http3Stream.counterBound ∧
      request.ticket < Http3Stream.counterBound
  | .prefix id _ | .pushHeader id _ | .frame id _ | .encoder id _
  | .finish id | .raw id _ => VarInt id
  | .decoder id instruction => VarInt id ∧ DecoderOperands instruction
  | .reset id error | .stop id error => VarInt id ∧ VarInt error.code
  | .close error => VarInt error.code
  | .shutdown cause => cause.Valid
  | .discardEarly old fresh => old < fresh ∧ fresh < Http3Stream.counterBound
  | .keepalive => True

/-- An output has exactly the protocol encoding selected under the peer's
current QPACK maximum, and legal operands for the multiplexed stream service. -/
def LowerEncodable (maximum : Nat) (out : Lower) : Prop :=
  LowerOperands out ∧ ∃ bytes, Interface.StreamBytes maximum out bytes

def QueueEncodable (state : Connection) : Prop :=
  ∀ out ∈ state.lower, LowerEncodable state.peerSettings.table out

theorem initial_queue_encodable (c : Config) (n : Negotiated) :
    QueueEncodable (initial c n) := by
  simp [QueueEncodable, initial]

theorem encodable_prefix (maximum id kind : Nat) (stream : VarInt id) (type : VarInt kind) :
    LowerEncodable maximum (.prefix id kind) := by
  refine ⟨stream, some (id, Http3Spec.Writing.integer kind),
    Http3Spec.Writing.integer kind, ?_, rfl⟩
  apply Http3Spec.Writing.integer_encoding
  unfold VarInt Http3Spec.varintMax Wire.Varint.max at type
  omega

theorem encodable_push_header (maximum id push : Nat) (stream : VarInt id) (pid : VarInt push) :
    LowerEncodable maximum (.pushHeader id push) := by
  refine ⟨stream, some (id, Http3Spec.Writing.integer push),
    Http3Spec.Writing.integer push, ?_, rfl⟩
  apply Http3Spec.Writing.integer_encoding
  unfold VarInt Http3Spec.varintMax Wire.Varint.max at pid
  omega

theorem encodable_encoder (maximum id : Nat) (instruction : EncoderInstr) (stream : VarInt id) :
    LowerEncodable maximum (.encoder id instruction) :=
  ⟨stream, some (id, Qpack.Satisfiable.codec.writeEncoder instruction),
    Qpack.Satisfiable.codec.writeEncoder instruction,
    Qpack.Satisfiable.codec_meets.writeEncoder instruction, rfl⟩

theorem encodable_decoder (maximum id : Nat) (instruction : DecoderInstr) (stream : VarInt id)
    (operands : DecoderOperands instruction) :
    LowerEncodable maximum (.decoder id instruction) :=
  ⟨⟨stream, operands⟩, some (id, Qpack.Satisfiable.codec.writeDecoder instruction),
    Qpack.Satisfiable.codec.writeDecoder instruction,
    Qpack.Satisfiable.codec_meets.writeDecoder instruction, rfl⟩

theorem encodable_settings {c : Config} (valid : ConfigValid c) (maximum id : Nat)
    (stream : VarInt id) : LowerEncodable maximum (.frame id (.settings c.localSettings)) := by
  obtain ⟨bytes, encoded⟩ := Interface.admitted_settings_encodable valid id maximum
  exact ⟨stream, some (id, bytes), encoded⟩

private theorem scalar_frame_encodes (frame : Http3Spec.Frame) (value : Nat)
    (type : frame.type < 2 ^ 62)
    (payload : Http3Spec.PayloadEncoding frame (Http3Spec.Writing.integer value)) :
    ∃ bytes, Http3Spec.EncodesFrame frame bytes := by
  let bytes := Http3Spec.Writing.integer value
  have length : bytes.length < 2 ^ 62 := by
    have width := Http3Spec.Writing.widthTag_bound value
    have sized := Http3Spec.Writing.integer_length value
    have cases : Http3Spec.Writing.widthTag value = 0 ∨
        Http3Spec.Writing.widthTag value = 1 ∨
        Http3Spec.Writing.widthTag value = 2 ∨
        Http3Spec.Writing.widthTag value = 3 := by omega
    rcases cases with h | h | h | h <;> simp [bytes, sized, h]
  exact ⟨_, _, _, bytes, Http3Spec.Writing.integer_encoding _ type, payload,
    Http3Spec.Writing.integer_encoding _ length, rfl⟩

theorem encodable_cancel_push (maximum id push : Nat) (stream : VarInt id) (pid : VarInt push) :
    LowerEncodable maximum (.frame id (.cancelPush push)) := by
  have fits : push < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at pid; omega
  obtain ⟨bytes, encoded⟩ := scalar_frame_encodes (.cancelPush push) push (by change 3 < 2 ^ 62; decide)
    (Http3Spec.Writing.integer_encoding push fits)
  exact ⟨stream, some (id, bytes), .cancelPush push, bytes, rfl, encoded, rfl⟩

theorem encodable_goaway (maximum id bound : Nat) (stream : VarInt id) (limit : VarInt bound) :
    LowerEncodable maximum (.frame id (.goaway bound)) := by
  have fits : bound < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at limit; omega
  obtain ⟨bytes, encoded⟩ := scalar_frame_encodes (.goaway bound) bound (by change 7 < 2 ^ 62; decide)
    (Http3Spec.Writing.integer_encoding bound fits)
  exact ⟨stream, some (id, bytes), .goaway bound, bytes, rfl, encoded, rfl⟩

theorem encodable_max_push (maximum id push : Nat) (stream : VarInt id) (pid : VarInt push) :
    LowerEncodable maximum (.frame id (.maxPushId push)) := by
  have fits : push < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at pid; omega
  obtain ⟨bytes, encoded⟩ := scalar_frame_encodes (.maxPushId push) push (by change 13 < 2 ^ 62; decide)
    (Http3Spec.Writing.integer_encoding push fits)
  exact ⟨stream, some (id, bytes), .maxPushId push, bytes, rfl, encoded, rfl⟩

theorem encodable_data {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) (maximum : Nat) (stream : VarInt id) :
    LowerEncodable maximum (.frame id (.data bytes)) := by
  obtain ⟨wire, encoded⟩ := Interface.admitted_data_encodable accepted maximum
  exact ⟨stream, some (id, wire), encoded⟩

theorem encodable_unknown {s : Connection} {id kind : Nat} {bytes : Bytes}
    (accepted : CanSendUnknown s id kind bytes) (maximum : Nat) (stream : VarInt id) :
    LowerEncodable maximum (.frame id (.unknown kind bytes)) := by
  obtain ⟨wire, encoded⟩ := Interface.admitted_unknown_encodable accepted maximum
  exact ⟨stream, some (id, wire), encoded⟩

theorem encodable_headers {maximum id : Nat} {sec : Section}
    (fits : SectionFits maximum sec 0) (stream : VarInt id) :
    LowerEncodable maximum (.frame id (.headers sec)) := by
  obtain ⟨wire, encoded⟩ := Interface.fitting_headers_encodable (id := id) fits
  exact ⟨stream, some (id, wire), encoded⟩

theorem encodable_promise {c : Config} {s : Connection} {parent push : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : CanPromise c s parent push fields sec overrideLimit) (stream : VarInt parent) :
    LowerEncodable s.peerSettings.table (.frame parent (.pushPromise push sec)) := by
  obtain ⟨wire, encoded⟩ := Interface.admitted_promise_encodable accepted
  exact ⟨stream, some (parent, wire), encoded⟩

/-- The two automatic status responses have short literal encodings under
every peer table setting. They never depend on dynamic-table capacity. -/
theorem automatic_status_fits (maximum status : Nat) (automatic : status = 100 ∨ status = 431) :
    SectionFits maximum (literalSection (statusFields status)) 0 := by
  refine ⟨Qpack.Satisfiable.codec.writeSection maximum 0 0
    (literalSection (statusFields status)).lines,
    Qpack.Satisfiable.codec_meets.writeSection maximum 0 0 _, ?_⟩
  rcases automatic with rfl | rfl <;>
    simp [Qpack.Satisfiable.codec, Qpack.encodePrefix, Qpack.encodeRequiredInsertCount]
  all_goals
    simp [VarInt, literalSection, statusFields, Qpack.Satisfiable.repsBytes,
      Qpack.Satisfiable.repBytes, Qpack.strEncode, Qpack.intEncode, ascii]
    decide +kernel

/-- A zero Required Insert Count has the same prefix at every capacity.
This is what lets pre-SETTINGS static field sections remain queued while
the first peer SETTINGS advertises a nonzero table. -/
theorem sectionFits_zero_capacity {before after extra : Nat} {sec : Section}
    (zero : sec.required = 0) (fits : SectionFits before sec extra) :
    SectionFits after sec extra := by
  obtain ⟨bytes, ⟨pfx, reps, encoded, represented, joined⟩, bound⟩ := fits
  refine ⟨bytes, ⟨pfx, reps, ?_, represented, joined⟩, bound⟩
  simpa [Qpack.PrefixOctets, zero, Qpack.encodeRequiredInsertCount] using encoded

theorem encodesFields_zero_required {c : Config} {s : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} (zero : s.peerSettings.table = 0)
    (valid : EncodesFields c s id fields sec) : sec.required = 0 := by
  by_contra positive
  have bound := valid.1.2.1 positive
  simp [zero] at bound

theorem lowerChoice_encodable {maximum : Nat} {before after : Lower}
    (encoded : LowerEncodable maximum before) (choice : LowerChoice before after) :
    LowerEncodable maximum after := by
  have errorChoice : ∀ {required chosen : Error}, VarInt required.code →
      ErrorChoice required chosen → VarInt chosen.code := by
    intro required chosen valid permitted
    rcases permitted with rfl | ⟨_, n, rfl, bound, _⟩ | ⟨_, rfl⟩
    · exact valid
    · exact bound
    · unfold VarInt Error.code Http3Spec.H3Error.code; decide
  cases choice with
  | same => exact encoded
  | reset id required chosen choice =>
    exact ⟨⟨encoded.1.1, errorChoice encoded.1.2 choice⟩, none, rfl⟩
  | stop id required chosen choice =>
    exact ⟨⟨encoded.1.1, errorChoice encoded.1.2 choice⟩, none, rfl⟩
  | close required chosen choice =>
    exact ⟨errorChoice encoded.1 choice, none, rfl⟩

theorem emit_queue_encodable {s : Connection} {lower : List Lower} {upper : List Upper}
    (queued : QueueEncodable s)
    (added : ∀ out ∈ lower, LowerEncodable s.peerSettings.table out) :
    QueueEncodable (emit s lower upper) := by
  intro out member
  rcases List.mem_append.mp member with old | fresh
  · exact queued out old
  · exact added out fresh

/-- Deferred decoder feedback remembers legal stream identities. -/
def FeedbackOperands (state : Connection) : Prop :=
  ∀ item ∈ state.qpack.feedback, DecoderOperands item.1

theorem flushFeedback_queue_encodable {s : Connection} (queued : QueueEncodable s)
    (decoder : ∀ id, s.localDecoder = some id → VarInt id)
    (feedback : FeedbackOperands s) : QueueEncodable (flushFeedback s) := by
  cases opened : s.localDecoder with
  | none => simpa [flushFeedback, opened] using queued
  | some id =>
    have stream := decoder id opened
    by_cases empty : s.qpack.feedback.isEmpty = true
    · by_cases zero : s.qpack.decoding.insertCount - s.qpack.reportedReceived = 0
      · simpa [flushFeedback, opened, empty, zero] using queued
      · simp only [flushFeedback, opened, empty, ite_true, zero, ite_false]
        apply emit_queue_encodable (upper := []) queued
        intro out member
        simp only [List.mem_singleton] at member
        subst out
        exact encodable_decoder _ _ _ stream (by simp only [DecoderOperands]; omega)
    · simp only [flushFeedback, opened, empty]
      apply emit_queue_encodable (upper := []) queued
      intro out member
      obtain ⟨item, itemMember, rfl⟩ := List.mem_map.mp member
      exact encodable_decoder _ _ _ stream (feedback item itemMember)

theorem encodable_finish (maximum id : Nat) (stream : VarInt id) :
    LowerEncodable maximum (.finish id) := ⟨stream, none, rfl⟩

theorem encodable_reset (maximum id : Nat) (error : Error)
    (stream : VarInt id) (code : VarInt error.code) :
    LowerEncodable maximum (.reset id error) := ⟨⟨stream, code⟩, none, rfl⟩

theorem encodable_stop (maximum id : Nat) (error : Error)
    (stream : VarInt id) (code : VarInt error.code) :
    LowerEncodable maximum (.stop id error) := ⟨⟨stream, code⟩, none, rfl⟩

theorem encodable_close (maximum : Nat) (error : Error) (code : VarInt error.code) :
    LowerEncodable maximum (.close error) := ⟨code, none, rfl⟩

theorem connectionError_queue_encodable {s : Connection} (queued : QueueEncodable s)
    (error : Error) (code : VarInt error.code) : QueueEncodable (connectionError s error) := by
  unfold connectionError
  apply emit_queue_encodable (upper := [.closed (.application error.code)]) queued
  intro out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_close _ _ code

theorem wireChoices_queue_encodable {before result chosen : Connection}
    (queued : QueueEncodable result) (choices : WireChoices before result chosen) :
    QueueEncodable chosen := by
  rcases choices with rfl | ⟨old, fresh, produced, sizes, choices, rfl⟩
  · exact queued
  · have transfer : ∀ (left right : List Lower), left.length = right.length →
        (∀ pair ∈ left.zip right, LowerChoice pair.1 pair.2) →
        (∀ out ∈ left, LowerEncodable result.peerSettings.table out) →
        ∀ out ∈ right, LowerEncodable result.peerSettings.table out := by
      intro left
      induction left with
      | nil =>
        intro right size _ _ out member
        have empty : right = [] := List.eq_nil_of_length_eq_zero size.symm
        simp [empty] at member
      | cons first rest ih =>
        intro right size paired encoded out member
        cases right with
        | nil => simp at size
        | cons head tail =>
          simp only [List.mem_cons] at member
          rcases member with rfl | member
          · exact lowerChoice_encodable (encoded first (by simp)) (paired (first, out) (by simp))
          · exact ih tail (by simpa using size) (by
              intro pair pairMember
              exact paired pair (by simp [pairMember]))
              (by intro value valueMember; exact encoded value (by simp [valueMember])) out member
    intro out member
    rcases List.mem_append.mp member with oldMember | freshMember
    · exact queued out (by rw [produced]; exact List.mem_append_left _ oldMember)
    · exact transfer old fresh sizes choices
        (by intro value valueMember; exact queued value (by rw [produced]; simp [valueMember]))
        out freshMember

theorem closeNotifications_queue_encodable (c : Config) (before after : Connection)
    (queued : QueueEncodable after) : QueueEncodable (closeNotifications c before after) := by
  classical
  unfold closeNotifications
  split
  · rename_i closing
    clear closing
    generalize after.streamIds = ids
    induction ids generalizing after with
    | nil => exact queued
    | cons id ids ih =>
      simp only [List.foldl_cons]
      split
      · exact ih _ queued
      · apply ih
        apply emit_queue_encodable queued
        simp
  · exact queued

theorem drain_queue_encodable {s next : Connection} {c : Config} {lowerCount upperCount : Nat}
    (queued : QueueEncodable s) (step : Step c s (.drain lowerCount upperCount) next) :
    QueueEncodable next := by
  obtain ⟨_, _, rfl⟩ := drain_successor step
  intro out member
  exact queued out (List.mem_of_mem_drop member)

/-- A writer satisfying the codec obligation cannot refuse a queued command
once the semantic invariant supplies its encoding. -/
theorem Interface.Obligations.queued_writer_encodes {σ : Type} {trust : SetupTrust}
    {impl : Interface.Engine σ} (ob : Interface.Obligations trust impl)
    (config : Config) (state : σ) (out : Lower)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state)
    (queued : QueueEncodable (impl.view state)) (member : out ∈ (impl.view state).lower) :
    impl.write state out ≠ .unencodable := by
  intro refused
  apply Interface.writeAllowed_not_refused (queued out member).2
  simpa only [refused] using ob.write config state out valid reachable

#print axioms lowerChoice_encodable
#print axioms drain_queue_encodable
#print axioms Interface.Obligations.queued_writer_encodes

end Http3Engine
