import Http3.Facts.Satisfiable

section

namespace Http3Spec.Fields
def lengthLine (value : String) (never : Bool) : Field :=
  ⟨Qpack.ascii "content-length", Qpack.ascii value, never⟩

end Http3Spec.Fields

end

section

set_option autoImplicit false
namespace Http3Spec.Properties.Exchange
open Http3Spec
/-- The field lines QPACK carries for a field list, with no N bit. -/
def lines (fs : FieldList) : List Qpack.FieldLine := fs.map fun f => ⟨f.1, f.2, false⟩

def headersReq : Frame := .headers reqSection
def headersResp : Frame := .headers respSection
def dataResp : Frame := .data body

def settingsBytes : Bytes := frameBytes FrameType.settings []
/-- A control stream: the stream type, then SETTINGS (§6.2.1). -/
def controlStream : Bytes := (Wire.Varint.write StreamType.control : Bytes) ++ settingsBytes
def requestStream : Bytes := frameBytes FrameType.headers reqSection
def responseStream : Bytes :=
  frameBytes FrameType.headers respSection ++ frameBytes FrameType.data body

/-! ### The request and the response -/

def reqFrame : SentFrame :=
  { state := clientStarted, connectDone := false, frame := headersReq, fields := reqFields,
    before := startup }

def respHeadFrame : SentFrame :=
  { state := serverStarted, connectDone := false, frame := headersResp, fields := respFields,
    before := startup }

def respDataFrame : SentFrame :=
  { state := serverStarted, connectDone := false, frame := dataResp, fields := [] }

/-- The response answers a GET. -/
def respInit : MsgState := { method := some (lit "GET") }

theorem split_one {α : Type} {x : α} {pre post : List α} {sf : α} (h : [x] = pre ++ sf :: post) :
    pre = [] ∧ sf = x ∧ post = [] := by
  cases pre with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
  | cons a pre => cases pre <;> simp at h

theorem split_two {α : Type} {x y : α} {pre post : List α} {sf : α} (h : [x, y] = pre ++ sf :: post) :
    (pre = [] ∧ sf = x ∧ post = [y]) ∨ (pre = [x] ∧ sf = y ∧ post = []) := by
  cases pre with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  | cons a pre =>
    cases pre with
    | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
             exact Or.inr ⟨by rw [h.1], h.2.1.symm, h.2.2.symm⟩
    | cons b pre => simp at h

/-- §4.1: the client sends one request, a valid GET, and closes the stream. -/
theorem request_history : MessageSendHistoryOk .request {} [reqFrame] (some .fin) false := by
  refine ⟨rfl, fun _ => rfl, fun h => absurd h (by decide), ⟨clientFresh, clientStarted, initial _, rfl,
    ⟨client_startup, trivial⟩, SendTransitions.nil _, fun code h => by simp at h⟩, ?_, ?_,
    fun h => absurd h (by simp), fun _ => ⟨?_, fun _ _ => by decide +kernel⟩⟩
  · intro pre sf post h
    obtain ⟨rfl, rfl, rfl⟩ := split_one h
    simp [reqFrame, ConnectWitness, sentMsg]
  · intro pre sf post h
    obtain ⟨rfl, rfl, rfl⟩ := split_one h
    refine ⟨rfl, headers_sendable _ (by decide +kernel), by decide, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel, fun h => absurd h (by decide), trivial⟩
  · rw [show (sentMsg .request {} [reqFrame]).phase = .body from by decide +kernel]; trivial

/-- §4.1: the server sends one final response, its content matching its
Content-Length, and closes the stream. -/
theorem response_history :
    MessageSendHistoryOk .response respInit [respHeadFrame, respDataFrame] (some .fin) false := by
  refine ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    ⟨serverFresh, serverStarted, initial _, rfl,
    ⟨server_startup, SendTransitions.nil _, trivial⟩, SendTransitions.nil _, fun code h => by simp at h⟩,
    ?_, ?_, fun h => absurd h (by simp), fun _ => ⟨?_, fun _ _ => by decide +kernel⟩⟩
  · intro pre sf post h
    rcases split_two h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [respHeadFrame, respDataFrame]
  · intro pre sf post h
    rcases split_two h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨rfl, headers_sendable _ (by decide +kernel), by decide, by decide, by decide, by decide,
        by decide +kernel, by decide +kernel, fun h => absurd h (by decide), trivial⟩
    · refine ⟨rfl, data_sendable _ (by decide), by decide, by decide, by decide, by decide,
        by decide +kernel, by decide +kernel, fun h => absurd h (by decide +kernel), trivial⟩
  · rw [show (sentMsg .response respInit [respHeadFrame, respDataFrame]).phase = .body from
      by decide +kernel]; trivial

/-- The state after processing `events` (the verdicts' next states). -/
noncomputable def after : ConnState → StreamState → List Event → ConnState × StreamState
  | c, s, [] => (c, s)
  | c, s, e :: es => after (step c s e).next.1 (step c s e).next.2 es

def settingsRaw : RawFrame := ⟨FrameType.settings, []⟩
def reqRaw : RawFrame := ⟨FrameType.headers, reqSection⟩
def respRaw : RawFrame := ⟨FrameType.headers, respSection⟩
def dataRaw : RawFrame := ⟨FrameType.data, body⟩

/-- The peer's control stream: its type, then SETTINGS (§6.2.1, §7.2.4). -/
def controlEvents : List Event := [.newUni, .streamType StreamType.control, .frame settingsRaw []]

/-- The server reads request stream 0: its opening, the request's HEADERS, FIN. -/
def requestEvents : List Event := [.newBidi 0, .frame reqRaw reqFields, .finish []]

/-- The client reads its request stream 0 after sending the request: the
response's HEADERS and DATA, then FIN. -/
def responseEvents : List Event :=
  [.sentHeaders reqFields, .frame respRaw respFields, .frame dataRaw [], .finish []]

theorem allowed_ok {v : Verdict} (h : (v.must = [] ∧ v.pushMust = []) ∧ v.mustReject = false) :
    Allowed v .ok := ⟨h.1.1, h.1.2, h.2⟩

noncomputable def serverAfterControl := after { role := .server } .fresh controlEvents
noncomputable def clientAfterControl := after { role := .client } .fresh controlEvents

theorem server_receives :
    Receives { role := .server } .fresh controlEvents serverAfterControl.1 serverAfterControl.2 ∧
    Receives serverAfterControl.1 .fresh requestEvents
      (after serverAfterControl.1 .fresh requestEvents).1
      (after serverAfterControl.1 .fresh requestEvents).2 := by
  refine ⟨?_, ?_⟩
  · refine .cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) .nil))
  · refine .cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) .nil))

theorem client_receives :
    Receives { role := .client } .fresh controlEvents clientAfterControl.1 clientAfterControl.2 ∧
    Receives clientAfterControl.1 StreamState.newRequest responseEvents
      (after clientAfterControl.1 StreamState.newRequest responseEvents).1
      (after clientAfterControl.1 StreamState.newRequest responseEvents).2 := by
  refine ⟨?_, ?_⟩
  · refine .cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) .nil))
  · refine .cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel)) (.cons (allowed_ok (by decide +kernel))
      (.cons (allowed_ok (by decide +kernel)) .nil)))

/-! ## The field sections are QPACK's -/

open Qpack.Properties.Exchange (encoded) in
/-- The client's QPACK encoder may send the request section: the peer's
SETTINGS carries no QPACK setting, so the maximum table capacity and the
blocked-stream limit are zero (RFC 9204 §3.2.3, §5). -/
theorem request_section_allowed :
    Qpack.EncodedSection
      (Qpack.EncoderState.initial (SettingsValues.ofParams []).qpackMaxTableCapacity
        (SettingsValues.ofParams []).qpackBlockedStreams) 0 (lines reqFields) reqSection [] := by
  have h := encoded (st := Qpack.EncoderState.initial 0 0) (sid := 0) (lines := lines reqFields)
    (base := 0) (reps := reqReps) rfl ?_ (by unfold Qpack.EncoderState.blockingOk; decide +kernel)
  · exact h
  · intro p hp
    simp only [reqReps, lines, reqFields, List.map, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨rfl, ⟨lit ":method", lit "GET"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨lit ":scheme", lit "https"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨fun h => absurd h (by decide), rfl, ⟨lit ":authority", []⟩, none, by decide +kernel, rfl⟩
    · exact ⟨rfl, ⟨lit ":path", lit "/"⟩, none, by decide +kernel, rfl, rfl⟩

open Qpack.Properties.Exchange (encoded) in
theorem response_section_allowed :
    Qpack.EncodedSection
      (Qpack.EncoderState.initial (SettingsValues.ofParams []).qpackMaxTableCapacity
        (SettingsValues.ofParams []).qpackBlockedStreams) 0 (lines respFields) respSection [] := by
  have h := encoded (st := Qpack.EncoderState.initial 0 0) (sid := 0) (lines := lines respFields)
    (base := 0) (reps := respReps) rfl ?_ (by unfold Qpack.EncoderState.blockingOk; decide +kernel)
  · exact h
  · intro p hp
    simp only [respReps, lines, respFields, List.map, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨rfl, ⟨lit ":status", lit "200"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨fun h => absurd h (by decide), rfl, ⟨lit "content-length", lit "0"⟩, none,
        by decide +kernel, rfl⟩

/-- Each receiver's QPACK decoder, with the settings it advertised (none, so
zero), decodes the HEADERS payload to exactly the field list its `step`
events carry. -/
theorem sections_decode :
    Qpack.decodeSection Qpack.floorLimits Qpack.strictPolicy
        (Qpack.DecoderState.initial serverFresh.settings.qpackMaxTableCapacity
          serverFresh.settings.qpackBlockedStreams) 0 reqSection = .decoded 0 (lines reqFields) ∧
    Qpack.decodeSection Qpack.floorLimits Qpack.strictPolicy
        (Qpack.DecoderState.initial clientFresh.settings.qpackMaxTableCapacity
          clientFresh.settings.qpackBlockedStreams) 0 respSection = .decoded 0 (lines respFields) ∧
    (lines reqFields).map (fun l => (l.name, l.value)) = reqFields ∧
    (lines respFields).map (fun l => (l.name, l.value)) = respFields := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-! ## Every rule at once -/

/-- RFC 9114 (with RFC 9204 for the field sections): one connection, a GET
answered with content, meets every rule on both sides at once. -/
theorem exchange_satisfies :
    -- Startup: each side opens its control stream and sends SETTINGS first.
    (InitialSendState clientFresh ∧ SendTransitions clientFresh startup clientStarted ∧
      ConnectionSendOk clientStarted) ∧
    (InitialSendState serverFresh ∧ SendTransitions serverFresh startup serverStarted ∧
      ConnectionSendOk serverStarted) ∧
    TransportParamsOk 3 ∧
    -- SETTINGS at the first send opportunity, waiting for no peer data.
    SettingsWithoutPeerData (fun _ trace => ∀ n, trace n = ⟨true, true, clientStarted⟩) ∧
    SettingsWithoutPeerData (fun _ trace => ∀ n, trace n = ⟨true, true, serverStarted⟩) ∧
    -- The GET is closed for sending whatever responses arrive.
    RequestClosureIndependent (lit "GET") (fun _ closedAt => closedAt = true) ∧
    -- The request and the response, each closed with FIN.
    MessageSendHistoryOk .request {} [reqFrame] (some .fin) false ∧
    MessageSendHistoryOk .response respInit [respHeadFrame, respDataFrame] (some .fin) false ∧
    -- Their octets.
    EncodesUniHeader .control (Wire.Varint.write StreamType.control) ∧
    EncodesFrame (.settings []) settingsBytes ∧
    EncodesFrame headersReq requestStream ∧
    EncodesFrame headersResp (frameBytes FrameType.headers respSection) ∧
    EncodesFrame dataResp (frameBytes FrameType.data body) ∧
    -- What each receiver reads from those octets is what its events are.
    decodeVarint controlStream = some (StreamType.control, settingsBytes) ∧
    splitFrames settingsBytes = ([settingsRaw], []) ∧
    splitFrames requestStream = ([reqRaw], []) ∧
    splitFrames responseStream = ([respRaw, dataRaw], []) ∧
    (checkPayload settingsRaw).frame = some (.settings []) ∧
    (checkPayload reqRaw).frame = some headersReq ∧
    (checkPayload respRaw).frame = some headersResp ∧
    (checkPayload dataRaw).frame = some dataResp ∧
    -- Both receivers accept every event.
    Receives { role := .server } .fresh controlEvents serverAfterControl.1 serverAfterControl.2 ∧
    Receives serverAfterControl.1 .fresh requestEvents
      (after serverAfterControl.1 .fresh requestEvents).1
      (after serverAfterControl.1 .fresh requestEvents).2 ∧
    Receives { role := .client } .fresh controlEvents clientAfterControl.1 clientAfterControl.2 ∧
    Receives clientAfterControl.1 StreamState.newRequest responseEvents
      (after clientAfterControl.1 StreamState.newRequest responseEvents).1
      (after clientAfterControl.1 StreamState.newRequest responseEvents).2 ∧
    -- The field sections are QPACK sections of exactly those field lists.
    Qpack.EncodedSection (Qpack.EncoderState.initial 0 0) 0 (lines reqFields) reqSection [] ∧
    Qpack.EncodedSection (Qpack.EncoderState.initial 0 0) 0 (lines respFields) respSection [] ∧
    Qpack.decodeSection Qpack.floorLimits Qpack.strictPolicy (Qpack.DecoderState.initial 0 0) 0
      reqSection = .decoded 0 (lines reqFields) ∧
    Qpack.decodeSection Qpack.floorLimits Qpack.strictPolicy (Qpack.DecoderState.initial 0 0) 0
      respSection = .decoded 0 (lines respFields) := by
  refine ⟨⟨initial _, client_startup, rfl, _, _, rfl⟩, ⟨initial _, server_startup, rfl, _, _, rfl⟩,
    (by unfold TransportParamsOk; decide), settings_at_start _ ⟨rfl, _, _, rfl⟩,
    settings_at_start _ ⟨rfl, _, _, rfl⟩, fun _ => ⟨⟨true, rfl⟩, fun _ _ h => h⟩,
    request_history, response_history, ?_, ?_, ?_, ?_, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    server_receives.1, server_receives.2, client_receives.1, client_receives.2,
    request_section_allowed, response_section_allowed, sections_decode.1, sections_decode.2.1⟩
  · exact Wire.Varint.write_encodes _ (by decide)
  · exact frameBytes_encodes _ _ SettingsEncoding.nil (by decide) (by decide)
  · exact frameBytes_encodes _ _ rfl (by decide) (by decide +kernel)
  · exact frameBytes_encodes _ _ rfl (by decide) (by decide +kernel)
  · exact frameBytes_encodes _ _ rfl (by decide) (by decide +kernel)

end Http3Spec.Properties.Exchange
namespace Http3Spec.Properties.DoNothing
open Http3Spec

/-! ## Doing nothing does not meet the spec -/

/-- §6.2.1, §7.2.4: "Each side MUST initiate a single control stream at the
beginning of the connection and send its SETTINGS frame as the first frame on
this stream." An endpoint that has done nothing has not. -/
theorem initial_not_started {s : SendState} (h : InitialSendState s) : ¬ ConnectionSendOk s := by
  rintro ⟨opened, -⟩
  rw [h.1] at opened
  cases opened

/-- The same over its whole execution: an endpoint that stays as it started,
whatever peer data arrives, does not meet `SettingsWithoutPeerData`. -/
theorem idle_endpoint {s : SendState} (h : InitialSendState s) :
    ¬ SettingsWithoutPeerData (fun _ trace => ∀ n, trace n = ⟨true, true, s⟩) := by
  rintro ⟨⟨trace, run, n, -, -⟩, all⟩
  exact initial_not_started h (by have := all [] trace run n (by rw [run n]) (by rw [run n]); rwa [run n] at this)

/-- §4.1: a request stream closed without a request on it is not a sending
history; nor is any message stream ended cleanly with nothing sent. -/
theorem fin_without_message (k : MsgKind) (init : MsgState) (closed : Bool) :
    ¬ MessageSendHistoryOk k init [] (some .fin) closed := by
  rintro ⟨hinit, -, -, -, -, -, -, fin⟩
  have := (fin rfl).1
  simp only [sentMsg] at this
  rw [hinit] at this
  exact this

/-- §4.1: "After sending a request, a client MUST close the stream for
sending"; "After sending a final response, the server MUST close the stream
for sending." While the connection lives, a stream that is never closed is
not a sending history. -/
theorem never_closed (k : MsgKind) (init : MsgState) (frames : List SentFrame) :
    ¬ MessageSendHistoryOk k init frames none false := by
  rintro ⟨-, -, -, -, -, -, closed, -⟩
  cases closed rfl

/-- §4.1.2, §4.2: a receiver cannot carry on (`ok`) after a request whose field
name has an uppercase letter: H3_MESSAGE_ERROR is required. -/
theorem must_reject_uppercase :
    ¬ Allowed (step { role := .server } (.request 0 {} false)
      (.frame ⟨FrameType.headers, []⟩
        [(lit ":method", lit "GET"), (lit ":scheme", lit "https"), (lit ":authority", lit "a"),
         (lit ":path", lit "/"), (lit "Accept", lit "*/*")])) .ok := by
  rintro ⟨h, -⟩
  exact absurd h (by decide +kernel)

/-- §4.1: DATA before HEADERS on a request stream requires
H3_FRAME_UNEXPECTED. -/
theorem must_reject_data_first :
    ¬ Allowed (step { role := .server } (.request 0 {} false) (.frame ⟨FrameType.data, [1]⟩ [])) .ok := by
  rintro ⟨h, -⟩
  exact absurd h (by decide +kernel)

/-- §6.2.1: a control stream whose first frame is not SETTINGS requires
H3_MISSING_SETTINGS. -/
theorem must_reject_missing_settings :
    ¬ Allowed (step { role := .client } (.control false) (.frame ⟨FrameType.goaway, [0]⟩ [])) .ok := by
  rintro ⟨h, -⟩
  exact absurd h (by decide +kernel)

/-- §6.2.1: closing the control stream requires H3_CLOSED_CRITICAL_STREAM. -/
theorem must_reject_control_closed :
    ¬ Allowed (step { role := .client } (.control true) (.finish [])) .ok := by
  rintro ⟨h, -⟩
  exact absurd h (by decide +kernel)

end Http3Spec.Properties.DoNothing

end
