import Http3.Facts.Satisfiable

section

set_option autoImplicit false

/-!
# HTTP/3 messages: every valid request and response can be sent, received and finished

The rules for one HTTP message on a request stream (RFC 9114 §4.1: `msgFrame`,
`CanSendMessageFrame`, `MessageSendHistoryOk` for the sender; `step` for the
receiver), over arbitrary field lists and content.

Liveness.
* `request_finishes`: from any valid connection history, a client can send any
  request whose header section is valid by the shared HTTP rules
  (`HttpSemantics.sectionValid`, with its own scheme rules), with any content
  agreeing with its Content-Length and any valid trailer section, and close
  the stream; a server that has not rejected the stream by GOAWAY and knows the
  same schemes opens it and processes every frame and the clean end with no
  required error.
* `response_finishes`: the same for a server's interim responses, final
  response, content and trailers (none once a CONNECT tunnel is open), and the
  client that sent the request.
* `premises_hold`: the premises hold for a GET, a POST with content in two
  DATA frames and trailers, a CONNECT, and responses to each, among them a 103
  before the final response and a CONNECT tunnel carrying data.

Never stuck.
* `message_never_stuck`: whatever DATA and HEADERS frames a client or server
  has sent on a request stream under the rules, it can send more frames the
  rules allow and close the stream, and the whole is a `MessageSendHistoryOk`
  (`can_finish`: a header section if none was sent, the rest of the declared
  content, or nothing). A GET over https is valid whatever extension schemes
  the sender knows (`get_valid`).
* `request_receives`, `response_receives`: every frame a sender may send, the
  receiver accepts with no required error, reaching the same message state.

What the statements assume: the section and DATA octets fit a variable-length
integer (below 2^62, RFC 9000 §16); the server has not sent a GOAWAY covering
the stream (§5.2); sender and receiver know the same extension schemes
(§4.3.1). The section octets are any octets: that they are QPACK's encoding of
the field list is `FieldsFromQpack` (`Http3QpackBoundary`), and an encoder can
always produce one (`Qpack.Properties.Progress.encoder_never_stuck`). Push
streams and PUSH_PROMISE frames are not covered here.
-/

namespace Http3Spec.Properties.Message

open Http3Spec Http3Spec.Properties.Exchange

/-! ## One frame -/

theorem withConnect_false (m : MsgState) : m.withConnect false = m := by
  cases m
  simp [MsgState.withConnect]

/-- §4.1.2: DATA inside the content adds its length; it is an error only past
the Content-Length. -/
theorem msgFrame_data_body (k : MsgKind) (m : MsgState) (len : Nat) (fs : FieldList)
    (om : Bytes → Bool) (ht : m.tunnel = false) (hb : m.phase = .body) :
    msgFrame k m FrameType.data len fs om =
      ([], (match m.contentLength with
            | some n => errIf (decide (n < m.dataLen + len)) msgErr
            | none => []), { m with dataLen := m.dataLen + len }) := by
  cases hc : m.contentLength <;> simp [msgFrame, ht, hb, hc]

/-- §4.4: DATA in a tunnel is tunnel data. -/
theorem msgFrame_data_tunnel (k : MsgKind) (m : MsgState) (len : Nat) (fs : FieldList)
    (om : Bytes → Bool) (ht : m.tunnel = true) : msgFrame k m FrameType.data len fs om = ([], [], m) := by
  simp [msgFrame, ht]

/-- A frame other than DATA does not depend on its payload length. -/
theorem msgFrame_len (k : MsgKind) (m : MsgState) (t : Nat) (l₁ l₂ : Nat) (fs : FieldList)
    (om : Bytes → Bool) (ht : t ≠ FrameType.data) : msgFrame k m t l₁ fs om = msgFrame k m t l₂ fs om := by
  have hb : (t == FrameType.data) = false := by simp [ht]
  simp [msgFrame, hb]

/-- The message state a frame leads to does not depend on the scheme rules,
which decide only whether a request is malformed (§4.3.1). -/
theorem msgFrame_next (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om₁ om₂ : Bytes → Bool) :
    (msgFrame k m t len fs om₁).2.2 = (msgFrame k m t len fs om₂).2.2 := by
  unfold msgFrame headerSection
  repeat' split
  all_goals rfl

/-- Responses do not read the scheme rules at all. -/
theorem msgFrame_resp_om (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om₁ om₂ : Bytes → Bool)
    (hk : k ≠ .request := by decide) : msgFrame k m t len fs om₁ = msgFrame k m t len fs om₂ := by
  cases k
  · exact absurd rfl hk
  · rfl
  · rfl

/-- The receiver's view of a DATA or HEADERS frame on a request stream: the
required errors are those of `msgFrame`, and the stream moves to its next
message state. -/
theorem step_request_frame (c : ConnState) (sid : Nat) (m : MsgState) (a : Bool) (t : Nat) (p : Bytes)
    (fs : FieldList) (ht : t = FrameType.data ∨ t = FrameType.headers) :
    (Allowed (step c (.request sid m a) (.frame ⟨t, p⟩ fs)) .ok ↔
      (msgFrame .request m t p.length fs c.schemes.mandatoryAuthority).1 = [] ∧
        goawayCovers c.sentGoaway sid = false) ∧
    (step c (.request sid m a) (.frame ⟨t, p⟩ fs)).next =
      (c, .request sid (msgFrame .request m t p.length fs c.schemes.mandatoryAuthority).2.2 a) := by
  rcases ht with rfl | rfl <;>
  · rcases h : msgFrame .request m _ p.length fs c.schemes.mandatoryAuthority with ⟨e1, e2, m'⟩
    simp only [FrameType.data, FrameType.headers] at h
    simp [step, streamStep, messageFrame, messageFrameCore, checkPayload, h, Allowed, errIf,
      isReservedH2FrameType, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings,
      FrameType.goaway, FrameType.maxPushId, FrameType.pushPromise]

/-- The same on the client's side of a request stream, for the response. -/
theorem step_response_frame (c : ConnState) (m : MsgState) (t : Nat) (p : Bytes)
    (fs : FieldList) (ht : t = FrameType.data ∨ t = FrameType.headers) :
    (Allowed (step c (.response m) (.frame ⟨t, p⟩ fs)) .ok ↔
      (msgFrame .response m t p.length fs c.schemes.mandatoryAuthority).1 = []) ∧
    (step c (.response m) (.frame ⟨t, p⟩ fs)).next =
      (c, .response (msgFrame .response m t p.length fs c.schemes.mandatoryAuthority).2.2) := by
  rcases ht with rfl | rfl <;>
  · rcases h : msgFrame .response m _ p.length fs c.schemes.mandatoryAuthority with ⟨e1, e2, m'⟩
    simp only [FrameType.data, FrameType.headers] at h
    simp [step, streamStep, messageFrame, messageFrameCore, checkPayload, h, Allowed, errIf,
      isReservedH2FrameType, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings,
      FrameType.goaway, FrameType.maxPushId, FrameType.pushPromise]

/-- The required errors at the clean end of a message: the Content-Length
check when it ends in the content outside a tunnel (§4.1.2, §4.4). -/
def endErrors (m : MsgState) : List Err :=
  if m.tunnel = false ∧ m.phase = .body then (endOfMessage m).1 else []

/-- The clean end of a request stream (§4.1, §4.1.2, §7.1). -/
theorem step_request_finish (c : ConnState) (sid : Nat) (m : MsgState) (a : Bool) :
    Allowed (step c (.request sid m a) (.finish [])) .ok ↔
      endErrors m = [] ∧ goawayCovers c.sentGoaway sid = false := by
  cases ht : m.tunnel <;> cases hp : m.phase <;>
    simp [step, streamStep, messageFinish, Allowed, errIf, endErrors, ht, hp]

/-- The clean end of the response on a request stream (§4.1, §4.1.2, §7.1):
it must follow a final response. -/
theorem step_response_finish (c : ConnState) (m : MsgState) :
    Allowed (step c (.response m) (.finish [])) .ok ↔
      (∀ b, m.phase ≠ .header b) ∧ endErrors m = [] := by
  cases ht : m.tunnel <;> cases hp : m.phase <;>
    simp [step, streamStep, messageFinish, Allowed, errIf, endErrors, ht, hp]

theorem step_request_finish_next (c : ConnState) (sid : Nat) (m : MsgState) (a : Bool) :
    (step c (.request sid m a) (.finish [])).next = (c, .request sid m a) := by
  simp [step, streamStep, messageFinish]

theorem step_response_finish_next (c : ConnState) (m : MsgState) :
    (step c (.response m) (.finish [])).next = (c, .response m) := by
  simp [step, streamStep, messageFinish]

/-! ## The header sections -/

/-- §4.1.2 with RFC 9110 §8.6: a Content-Length that is absent, equal to the
content's length, or on a message defined as having no content, makes no
error at the header section, and any length it imposes is the content's. -/
theorem clRule_ok (d : Option Bool) (cl : ContentLength) (total : Nat)
    (h : cl = .absent ∨ cl = .value total ∨ d = some false) :
    ∃ len strict, contentLengthRule d cl = ({}, len, strict) ∧ ∀ n, len = some n → n = total := by
  rcases h with rfl | rfl | rfl
  · rcases d with _ | _ | _
    all_goals exact ⟨none, false, rfl, fun _ h => by cases h⟩
  · rcases d with _ | _ | _
    · exact ⟨some total, false, rfl, fun _ h => by cases h; rfl⟩
    · exact ⟨none, false, rfl, fun _ h => by cases h⟩
    · exact ⟨some total, true, rfl, fun _ h => by cases h; rfl⟩
  · cases cl <;> exact ⟨none, false, rfl, fun _ h => by cases h⟩

/-- A request header section with no error (§4.1, §4.1.2, §4.3.1). -/
theorem msgFrame_request_header (m : MsgState) (b : Bool) (hp : m.phase = .header b)
    (ht : m.tunnel = false) (fs : FieldList) (om : Bytes → Bool) (len : Nat)
    (must : (requestHeaderCheckWith (fun _ => false) om fs).must = false)
    (may : (requestHeaderCheckWith (fun _ => false) om fs).may = false)
    {lenv : Option Nat} {strict : Bool}
    (hcl : contentLengthRule (definedWithContent .request (valuesOf fs ":method").head? none)
      (contentLengthOf fs) = ({}, lenv, strict)) :
    msgFrame .request m FrameType.headers len fs om =
      ([], [], { m with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                        clStrict := strict }) := by
  simp [msgFrame, headerSection, ht, hp, must, may, hcl, errIf, FrameType.headers, FrameType.data]

/-- An interim response (status below 200) with no error (§4.1, §4.1.2). -/
theorem msgFrame_interim (m : MsgState) (b : Bool) (hp : m.phase = .header b) (ht : m.tunnel = false)
    (fs : FieldList) (om : Bytes → Bool) (len : Nat) (valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
      (semanticsFields fs) = true)
    (st : Nat) (hst : statusOf fs = some st) (lt : st < 200) :
    msgFrame .response m FrameType.headers len fs om = ([], [], { m with phase := .header true }) := by
  simp [msgFrame, headerSection, ht, hp, valid, hst, lt, errIf, FrameType.headers, FrameType.data,
    responseHeaderCheck, responseHeaderCheckWith]

/-- A final response (status 200 or more) with no error (§4.1, §4.1.2, §4.4).
It opens a tunnel only for a 2xx answering CONNECT. -/
theorem msgFrame_final (m : MsgState) (b : Bool) (hp : m.phase = .header b) (ht : m.tunnel = false)
    (fs : FieldList) (om : Bytes → Bool) (len : Nat) (valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
      (semanticsFields fs) = true)
    (st : Nat) (hst : statusOf fs = some st) (ge : 200 ≤ st)
    {lenv : Option Nat} {strict : Bool}
    (hcl : contentLengthRule (definedWithContent .response m.method (some st)) (contentLengthOf fs) =
      ({}, lenv, strict)) :
    ∃ tun, msgFrame .response m FrameType.headers len fs om =
      ([], [], { m with phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun,
                        finalFields := some fs }) ∧
      (tun = true → m.method = some (lit "CONNECT") ∧ st < 300) := by
  have nlt : ¬ st < 200 := by omega
  refine ⟨m.method == some (lit "CONNECT") && (decide (200 ≤ st) && decide (st < 300)), ?_, ?_⟩
  · simp [msgFrame, headerSection, ht, hp, valid, hst, nlt, hcl, errIf, FrameType.headers,
      FrameType.data, responseHeaderCheck, responseHeaderCheckWith]
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.2⟩

/-- A trailer section with no error ends the content (§4.1, §4.1.2). -/
theorem msgFrame_trailers (k : MsgKind) (m : MsgState) (hp : m.phase = .body) (ht : m.tunnel = false)
    (fs : FieldList) (om : Bytes → Bool) (len : Nat) (valid : HttpSemantics.sectionValid .http3 .trailers (fun _ => false) (fun _ => false)
      (semanticsFields fs) = true)
    (hend : endOfMessage m = ([], [])) :
    msgFrame k m FrameType.headers len fs om = ([], [], { m with phase := .trailers }) := by
  simp [msgFrame, ht, hp, valid, hend, errIf, FrameType.headers, FrameType.data, trailersCheck,
    trailersCheckWith]

theorem endOfMessage_ok (m : MsgState) (h : ∀ n, m.contentLength = some n → m.dataLen = n) :
    endOfMessage m = ([], []) := by
  unfold endOfMessage
  cases hc : m.contentLength with
  | none => rfl
  | some n => simp [h n hc]

/-! ## Sending: a message as a list of frames -/

/-- The frames of one message, each with its decompressed fields. -/
abbrev Items := List (Frame × FieldList)

/-- The message state the frames lead to from `m` (as `sentMsg`). -/
def itemsMsg (k : MsgKind) : MsgState → Items → MsgState
  | m, [] => m
  | m, (f, fs) :: rest => itemsMsg k (msgFrame k m f.type f.dataLen fs).2.2 rest

/-- Each frame allowed by `CanSendMessageFrame` from sender state `s` in the
message state the ones before it reached. -/
def SendsItems (k : MsgKind) (s : SendState) : MsgState → Items → Prop
  | _, [] => True
  | m, (f, fs) :: rest =>
    CanSendMessageFrame s k m f fs ∧ SendsItems k s (msgFrame k m f.type f.dataLen fs).2.2 rest

theorem itemsMsg_append (k : MsgKind) : ∀ (m : MsgState) (a b : Items),
    itemsMsg k m (a ++ b) = itemsMsg k (itemsMsg k m a) b
  | _, [], _ => rfl
  | _, (_, _) :: a, b => itemsMsg_append k _ a b

theorem sendsItems_append (k : MsgKind) (s : SendState) : ∀ (m : MsgState) (a b : Items),
    SendsItems k s m a → SendsItems k s (itemsMsg k m a) b → SendsItems k s m (a ++ b)
  | _, [], _, _, hb => hb
  | _, (_, _) :: a, b, ha, hb => ⟨ha.1, sendsItems_append k s _ a b ha.2 hb⟩

/-- The frames sent: each from sender state `s`, the connection actions
`before` ahead of the first, no CONNECT completed and no peer HEADERS seen. -/
def sentFrames (s : SendState) : List SendAction → Items → List SentFrame
  | _, [] => []
  | before, (f, fs) :: rest =>
    { state := s, connectDone := false, frame := f, fields := fs, before := before } :: sentFrames s [] rest

theorem sentMsg_sentFrames (k : MsgKind) (s : SendState) :
    ∀ (m : MsgState) (before : List SendAction) (items : Items),
      sentMsg k m (sentFrames s before items) = itemsMsg k m items
  | _, _, [] => rfl
  | m, before, (f, fs) :: rest => by
    simp only [sentFrames, sentMsg, itemsMsg, withConnect_false]
    exact sentMsg_sentFrames k s _ [] rest

theorem sentMsg_append (k : MsgKind) : ∀ (m : MsgState) (pre post : List SentFrame),
    sentMsg k m (pre ++ post) = sentMsg k (sentMsg k m pre) post
  | _, [], _ => rfl
  | _, _ :: pre, post => sentMsg_append k _ pre post

theorem sentFrames_mem (s : SendState) : ∀ (before : List SendAction) (items : Items) (sf : SentFrame),
    sf ∈ sentFrames s before items →
      sf.state = s ∧ sf.connectDone = false ∧ sf.peerHeaders = [] ∧ (sf.frame, sf.fields) ∈ items
  | _, [], _, h => by cases h
  | before, (f, fs) :: rest, sf, h => by
    simp only [sentFrames, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, rfl, rfl, List.mem_cons_self⟩
    · obtain ⟨a, b, c, d⟩ := sentFrames_mem s [] rest sf h
      exact ⟨a, b, c, List.mem_cons_of_mem _ d⟩

/-- Every frame obeys `CanSendMessageFrame` in the state the frames before it
reached, as `MessageSendHistoryOk` asks. -/
theorem sends_split (k : MsgKind) (s : SendState) :
    ∀ (m : MsgState) (before : List SendAction) (items : Items), SendsItems k s m items →
      ∀ pre sf post, sentFrames s before items = pre ++ sf :: post →
        CanSendMessageFrame sf.state k ((sentMsg k m pre).withConnect sf.connectDone) sf.frame sf.fields
  | _, _, [], _, pre, sf, post, h => by cases pre <;> cases h
  | m, before, (f, fs) :: rest, hs, pre, sf, post, h => by
    cases pre with
    | nil =>
      simp only [sentFrames, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa [sentMsg, withConnect_false] using hs.1
    | cons x pre =>
      simp only [sentFrames, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := sends_split k s _ [] rest hs.2 pre sf post h
      simpa [sentMsg, withConnect_false] using this

theorem connHistory (s : SendState) : ∀ (initial : SendState) (before : List SendAction) (items : Items),
    SendTransitions initial before s → (∀ p ∈ items, s.afterFrame p.1 p.2 = s) →
      MessageConnectionHistory initial (sentFrames s before items)
  | _, _, [], _, _ => trivial
  | initial, before, (f, fs) :: rest, h, ident => by
    refine ⟨h, ?_⟩
    rw [show s.afterFrame f fs = s from ident _ List.mem_cons_self]
    exact connHistory s s [] rest (SendTransitions.nil _) (fun p hp => ident p (List.mem_cons_of_mem _ hp))

theorem flatMap_peer_nil : ∀ (l : List SentFrame), (∀ sf ∈ l, sf.peerHeaders = []) →
    l.flatMap (·.peerHeaders) = []
  | [], _ => rfl
  | sf :: l, h => by
    rw [List.flatMap_cons, h sf List.mem_cons_self, flatMap_peer_nil l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- A message whose frames are all allowed, sent from one sender state reached
by a valid connection history and closed with FIN once complete, is a valid
sending history (`MessageSendHistoryOk`). -/
theorem history_ok (k : MsgKind) (init : MsgState) (initial s : SendState) (before : List SendAction)
    (items : Items) (role : match k with | .request => initial.role = .client | _ => initial.role = .server)
    (hinit : init = { method := init.method }) (hreq : k = .request → init.method = none)
    (hpush : k ≠ .push) (initOk : InitialSendState initial)
    (hist : SendTransitions initial before s) (ident : ∀ p ∈ items, s.afterFrame p.1 p.2 = s)
    (ne : items ≠ []) (sends : SendsItems k s init items)
    (complete : ∀ b, (itemsMsg k init items).phase ≠ .header b)
    (content : (itemsMsg k init items).tunnel = false → (itemsMsg k init items).phase = .body →
      endOfMessage (itemsMsg k init items) = ([], [])) :
    MessageSendHistoryOk k init (sentFrames s before items) (some .fin) false := by
  refine ⟨hinit, hreq, fun h => absurd h hpush, ?_, ?_, sends_split k s init before items sends, ?_, ?_⟩
  · refine ⟨initial, s, initOk, role, connHistory s initial before items hist ident, ?_, ?_⟩
    · cases hl : (sentFrames s before items).getLast? with
      | none =>
        cases items with
        | nil => exact absurd rfl ne
        | cons p rest => simp [sentFrames] at hl
      | some sf =>
        obtain ⟨hs, -, -, hm⟩ := sentFrames_mem s before items sf (List.mem_of_getLast? hl)
        simp only
        rw [hs, ident _ hm]
        exact SendTransitions.nil _
    · intro code h
      cases h
  · intro pre sf post h
    have mem : ∀ x ∈ pre ++ [sf], x ∈ sentFrames s before items := by
      intro x hx
      rw [h]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ List.mem_cons_self
    have hc := (sentFrames_mem s before items sf (mem sf (by simp))).2.1
    have hp := flatMap_peer_nil (pre ++ [sf]) (fun x hx => (sentFrames_mem s before items x (mem x hx)).2.2.1)
    rw [hc]
    simp [ConnectWitness, hp, receivedConnectComplete]
  · intro h
    cases h
  · intro _
    rw [sentMsg_sentFrames]
    refine ⟨?_, content⟩
    cases hph : (itemsMsg k init items).phase with
    | header b => exact absurd hph (complete b)
    | body => trivial
    | trailers => trivial

/-! ## DATA frames -/

theorem data_type (d : Bytes) :
    (Frame.data d).type ≠ FrameType.cancelPush ∧ (Frame.data d).type ≠ FrameType.settings ∧
      (Frame.data d).type ≠ FrameType.goaway ∧ (Frame.data d).type ≠ FrameType.maxPushId := by
  simp [Frame.type, FrameType.data, FrameType.cancelPush, FrameType.settings, FrameType.goaway,
    FrameType.maxPushId]

def dataItems (chunks : List Bytes) : Items := chunks.map fun d => (.data d, [])

theorem dataItems_append (a b : List Bytes) : dataItems (a ++ b) = dataItems a ++ dataItems b := by
  simp [dataItems]

/-- §4.1, §4.1.2: in the content, outside a tunnel, DATA frames whose lengths
stay within the Content-Length can all be sent, and add their lengths. -/
theorem data_sends (k : MsgKind) (s : SendState)
    (role : match k with | .request => s.role = .client | .response | .push => s.role = .server) :
    ∀ (m : MsgState) (chunks : List Bytes), m.tunnel = false → m.phase = .body →
      (∀ d ∈ chunks, d.length < 2 ^ 62) →
      (∀ n, m.contentLength = some n → m.dataLen + (chunks.map List.length).sum ≤ n) →
      SendsItems k s m (dataItems chunks) ∧
        itemsMsg k m (dataItems chunks) = { m with dataLen := m.dataLen + (chunks.map List.length).sum }
  | m, [], _, _, _, _ => ⟨trivial, by simp [itemsMsg, dataItems]⟩
  | m, d :: ds, ht, hb, hsz, hcl => by
    have step := msgFrame_data_body k m d.length [] (fun _ => false) ht hb
    have step' := msgFrame_data_body k m d.length [] s.schemes.mandatoryAuthority ht hb
    have rest := data_sends k s role { m with dataLen := m.dataLen + d.length } ds ht hb
      (fun x hx => hsz x (List.mem_cons_of_mem _ hx))
      (fun n hn => by have := hcl n hn; simp only [List.map_cons, List.sum_cons] at this; simp; omega)
    simp only [dataItems, List.map_cons] at rest ⊢
    refine ⟨⟨⟨role, data_sendable d (hsz d List.mem_cons_self), (data_type d).1, (data_type d).2.1,
      (data_type d).2.2.1, (data_type d).2.2.2,
      ?_, ?_, fun h => absurd h (by simp [ht]), trivial⟩, ?_⟩, ?_⟩
    · show (msgFrame k m FrameType.data d.length [] _).1 = []
      rw [step']
    · show (msgFrame k m FrameType.data d.length [] _).2.1 = []
      rw [step']
      cases hc : m.contentLength with
      | none => rfl
      | some n =>
        have := hcl n hc
        simp only [List.map_cons, List.sum_cons] at this
        simp [errIf]
        omega
    · show SendsItems k s (msgFrame k m FrameType.data d.length [] _).2.2 _
      rw [step]
      exact rest.1
    · show itemsMsg k (msgFrame k m FrameType.data d.length [] _).2.2 _ = _
      rw [step, rest.2]
      simp [Nat.add_assoc]

/-- §4.4: once CONNECT has completed, DATA frames of any length can be sent. -/
theorem tunnel_data_sends (k : MsgKind) (s : SendState)
    (role : match k with | .request => s.role = .client | .response | .push => s.role = .server) :
    ∀ (m : MsgState) (chunks : List Bytes), m.tunnel = true → (∀ d ∈ chunks, d.length < 2 ^ 62) →
      SendsItems k s m (dataItems chunks) ∧ itemsMsg k m (dataItems chunks) = m
  | m, [], _, _ => ⟨trivial, rfl⟩
  | m, d :: ds, ht, hsz => by
    have step := msgFrame_data_tunnel k m d.length [] (fun _ => false) ht
    have step' := msgFrame_data_tunnel k m d.length [] s.schemes.mandatoryAuthority ht
    have rest := tunnel_data_sends k s role m ds ht (fun x hx => hsz x (List.mem_cons_of_mem _ hx))
    simp only [dataItems, List.map_cons] at rest ⊢
    refine ⟨⟨⟨role, data_sendable d (hsz d List.mem_cons_self), (data_type d).1, (data_type d).2.1,
      (data_type d).2.2.1, (data_type d).2.2.2,
      ?_, ?_, fun _ => Or.inl rfl, trivial⟩, ?_⟩, ?_⟩
    · show (msgFrame k m FrameType.data d.length [] _).1 = []
      rw [step']
    · show (msgFrame k m FrameType.data d.length [] _).2.1 = []
      rw [step']
    · show SendsItems k s (msgFrame k m FrameType.data d.length [] _).2.2 _
      rw [step]
      exact rest.1
    · show itemsMsg k (msgFrame k m FrameType.data d.length [] _).2.2 _ = _
      rw [step, rest.2]

/-! ## HEADERS frames -/

theorem headers_type (h : Bytes) :
    (Frame.headers h).type ≠ FrameType.cancelPush ∧ (Frame.headers h).type ≠ FrameType.settings ∧
      (Frame.headers h).type ≠ FrameType.goaway ∧ (Frame.headers h).type ≠ FrameType.maxPushId ∧
      FrameType.headers ≠ FrameType.data := by
  simp [Frame.type, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.goaway,
    FrameType.maxPushId, FrameType.data]

/-- A HEADERS frame whose field section has no error can be sent outside a
tunnel. -/
theorem canSend_headers (s : SendState) (k : MsgKind) (m : MsgState) (sec : Bytes) (fs : FieldList)
    (role : match k with | .request => s.role = .client | .response | .push => s.role = .server)
    (size : sec.length < 2 ^ 62) (ht : m.tunnel = false)
    (e1 : (msgFrame k m FrameType.headers 0 fs s.schemes.mandatoryAuthority).1 = [])
    (e2 : (msgFrame k m FrameType.headers 0 fs s.schemes.mandatoryAuthority).2.1 = []) :
    CanSendMessageFrame s k m (.headers sec) fs :=
  ⟨role, headers_sendable sec size, (headers_type sec).1, (headers_type sec).2.1, (headers_type sec).2.2.1,
    (headers_type sec).2.2.2.1, e1, e2, fun h => absurd h (by simp [ht]), trivial⟩

/-- The trailer section, if any. -/
def trailerItems (trailer : Option (FieldList × Bytes)) : Items :=
  trailer.toList.map fun t => (.headers t.2, t.1)

/-- §4.1: after the content, a trailer section with no error can be sent, and
the message is then complete. -/
theorem trailer_sends (k : MsgKind) (s : SendState)
    (role : match k with | .request => s.role = .client | .response | .push => s.role = .server)
    (m : MsgState) (hp : m.phase = .body) (ht : m.tunnel = false) (hend : endOfMessage m = ([], []))
    (trailer : Option (FieldList × Bytes))
    (valid : ∀ t ∈ trailer, HttpSemantics.sectionValid .http3 .trailers (fun _ => false) (fun _ => false)
      (semanticsFields t.1) = true)
    (size : ∀ t ∈ trailer, t.2.length < 2 ^ 62) :
    SendsItems k s m (trailerItems trailer) ∧ (∀ b, (itemsMsg k m (trailerItems trailer)).phase ≠ .header b) ∧
      ((itemsMsg k m (trailerItems trailer)).tunnel = false →
        (itemsMsg k m (trailerItems trailer)).phase = .body → endOfMessage (itemsMsg k m (trailerItems trailer)) =
          ([], [])) := by
  cases trailer with
  | none =>
    refine ⟨trivial, ?_, fun _ _ => hend⟩
    intro b h
    simp only [trailerItems, Option.toList, List.map_nil, itemsMsg] at h
    rw [hp] at h
    cases h
  | some t =>
    have v := valid t rfl
    have e := msgFrame_trailers k m hp ht t.1 s.schemes.mandatoryAuthority 0 v hend
    have e' := msgFrame_trailers k m hp ht t.1 (fun _ => false) 0 v hend
    simp only [trailerItems, Option.toList, List.map_cons, List.map_nil]
    refine ⟨⟨canSend_headers s k m t.2 t.1 role (size t rfl) ht (by rw [e]) (by rw [e]), trivial⟩, ?_, ?_⟩
    · intro b h
      simp only [itemsMsg] at h
      rw [show (Frame.headers t.2).type = FrameType.headers from rfl,
        show (Frame.headers t.2).dataLen = 0 from rfl, e'] at h
      cases h
    · intro _ h
      simp only [itemsMsg] at h
      rw [show (Frame.headers t.2).type = FrameType.headers from rfl,
        show (Frame.headers t.2).dataLen = 0 from rfl, e'] at h
      cases h

/-! ## Receiving what was sent -/

/-- The octets a frame's payload carries. -/
def payload : Frame → Bytes
  | .data d => d
  | .headers h => h
  | _ => []

/-- What the receiver reads for a sent frame: the frame and its fields. -/
def event (p : Frame × FieldList) : Event := .frame ⟨p.1.type, payload p.1⟩ p.2

/-- The frames of a message are DATA and HEADERS. -/
def MessageFrame : Frame → Prop
  | .data _ => True
  | .headers _ => True
  | _ => False

theorem afterFrame_message (s : SendState) (f : Frame) (fs : FieldList) (h : MessageFrame f) :
    s.afterFrame f fs = s := by
  cases f <;> first | rfl | exact absurd h id

theorem receives_append : ∀ {c s c' s' c'' s''} (a b : List Event),
    Receives c s a c' s' → Receives c' s' b c'' s'' → Receives c s (a ++ b) c'' s''
  | _, _, _, _, _, _, [], _, .nil, hb => hb
  | _, _, _, _, _, _, _ :: a, b, .cons h rest, hb => .cons h (receives_append a b rest hb)

/-- §4.1, §7: every DATA and HEADERS frame a client may send on its request
stream, the server receives with no required error, reaching the same message
state, as long as it has not rejected the stream by GOAWAY (§5.2) and knows
the same schemes (§4.3.1). -/
theorem request_receives (c : ConnState) (sid : Nat) (a : Bool) (s : SendState)
    (rej : goawayCovers c.sentGoaway sid = false) (schemes : c.schemes = s.schemes) :
    ∀ (m : MsgState) (items : Items), SendsItems .request s m items → (∀ p ∈ items, MessageFrame p.1) →
      Receives c (.request sid m a) (items.map event) c (.request sid (itemsMsg .request m items) a)
  | _, [], _, _ => .nil
  | m, (f, fs) :: rest, hs, hf => by
    have ok := hs.1.2.2.2.2.2.2.1
    have next := request_receives c sid a s rej schemes _ rest hs.2 (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    cases f with
    | data d =>
      obtain ⟨hallow, hnext⟩ := step_request_frame c sid m a FrameType.data d fs (Or.inl rfl)
      refine .cons (hallow.mpr ⟨by rw [schemes]; exact ok, rej⟩) ?_
      show Receives (step c (.request sid m a) (.frame ⟨FrameType.data, d⟩ fs)).next.1
        (step c (.request sid m a) (.frame ⟨FrameType.data, d⟩ fs)).next.2 (rest.map event) c
        (.request sid (itemsMsg .request (msgFrame .request m FrameType.data d.length fs).2.2 rest) a)
      rw [hnext, msgFrame_next .request m FrameType.data d.length fs c.schemes.mandatoryAuthority (fun _ => false)]
      exact next
    | headers h =>
      obtain ⟨hallow, hnext⟩ := step_request_frame c sid m a FrameType.headers h fs (Or.inr rfl)
      have len := msgFrame_len .request m FrameType.headers h.length 0 fs c.schemes.mandatoryAuthority
        (headers_type h).2.2.2.2
      refine .cons (hallow.mpr ⟨by rw [len, schemes]; exact ok, rej⟩) ?_
      show Receives (step c (.request sid m a) (.frame ⟨FrameType.headers, h⟩ fs)).next.1
        (step c (.request sid m a) (.frame ⟨FrameType.headers, h⟩ fs)).next.2 (rest.map event) c
        (.request sid (itemsMsg .request (msgFrame .request m FrameType.headers 0 fs).2.2 rest) a)
      rw [hnext, len, msgFrame_next .request m FrameType.headers 0 fs c.schemes.mandatoryAuthority (fun _ => false)]
      exact next
    | _ => exact absurd (hf _ List.mem_cons_self) id

/-- The same for the frames a server may send in response on a request
stream, received by the client. -/
theorem response_receives (c : ConnState) (s : SendState) :
    ∀ (m : MsgState) (items : Items), SendsItems .response s m items → (∀ p ∈ items, MessageFrame p.1) →
      Receives c (.response m) (items.map event) c (.response (itemsMsg .response m items))
  | _, [], _, _ => .nil
  | m, (f, fs) :: rest, hs, hf => by
    have ok := hs.1.2.2.2.2.2.2.1
    have next := response_receives c s _ rest hs.2 (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    cases f with
    | data d =>
      obtain ⟨hallow, hnext⟩ := step_response_frame c m FrameType.data d fs (Or.inl rfl)
      refine .cons (hallow.mpr (by
        rw [msgFrame_resp_om .response m _ _ fs c.schemes.mandatoryAuthority s.schemes.mandatoryAuthority]
        exact ok)) ?_
      show Receives (step c (.response m) (.frame ⟨FrameType.data, d⟩ fs)).next.1
        (step c (.response m) (.frame ⟨FrameType.data, d⟩ fs)).next.2 (rest.map event) c
        (.response (itemsMsg .response (msgFrame .response m FrameType.data d.length fs).2.2 rest))
      rw [hnext, msgFrame_next .response m FrameType.data d.length fs c.schemes.mandatoryAuthority (fun _ => false)]
      exact next
    | headers h =>
      obtain ⟨hallow, hnext⟩ := step_response_frame c m FrameType.headers h fs (Or.inr rfl)
      have len := msgFrame_len .response m FrameType.headers h.length 0 fs c.schemes.mandatoryAuthority
        (headers_type h).2.2.2.2
      refine .cons (hallow.mpr (by
        rw [len, msgFrame_resp_om .response m _ _ fs c.schemes.mandatoryAuthority s.schemes.mandatoryAuthority]
        exact ok)) ?_
      show Receives (step c (.response m) (.frame ⟨FrameType.headers, h⟩ fs)).next.1
        (step c (.response m) (.frame ⟨FrameType.headers, h⟩ fs)).next.2 (rest.map event) c
        (.response (itemsMsg .response (msgFrame .response m FrameType.headers 0 fs).2.2 rest))
      rw [hnext, len, msgFrame_next .response m FrameType.headers 0 fs c.schemes.mandatoryAuthority (fun _ => false)]
      exact next
    | _ => exact absurd (hf _ List.mem_cons_self) id

theorem endErrors_nil (m : MsgState)
    (h : m.tunnel = false → m.phase = .body → endOfMessage m = ([], [])) : endErrors m = [] := by
  unfold endErrors
  split
  · rename_i hc
    rw [h hc.1 hc.2]
  · rfl

/-! ## Sender roles -/

theorem afterFrame_role (s : SendState) (f : Frame) (fs : FieldList) : (s.afterFrame f fs).role = s.role := by
  unfold SendState.afterFrame
  repeat' split
  all_goals rfl

theorem transition_role {s n : SendState} {a : SendAction} (h : SendTransition s a n) : n.role = s.role := by
  cases a with
  | openControl => obtain ⟨-, rfl⟩ := h; rfl
  | control f =>
    obtain ⟨-, -, rfl⟩ := h
    split
    · rfl
    · exact afterFrame_role _ _ _
  | promise _ _ => obtain ⟨-, rfl⟩ := h; exact afterFrame_role _ _ _
  | decodedPromise _ _ => obtain ⟨-, rfl⟩ := h; exact afterFrame_role _ _ _
  | openPush _ => obtain ⟨-, rfl⟩ := h; rfl
  | receiveControl _ => obtain ⟨-, rfl⟩ := h; rfl
  | receivePromise _ _ => obtain ⟨-, -, -, rfl⟩ := h; rfl
  | processRequest _ => obtain ⟨-, rfl⟩ := h; rfl
  | acceptPush _ => obtain ⟨-, rfl⟩ := h; rfl

theorem transitions_role : ∀ {s n : SendState} {acts : List SendAction}, SendTransitions s acts n → n.role = s.role
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons h rest => (transitions_role rest).trans (transition_role h)

/-! ## Opening and answering a request stream -/

/-- §6.1: a server accepts a client-initiated bidirectional stream it has not
rejected by GOAWAY, as a request stream. -/
theorem step_newBidi (c : ConnState) (sid : Nat) (hrole : c.role = .server) (hb : isClientBidi sid = true)
    (rej : goawayCovers c.sentGoaway sid = false) :
    Allowed (step c .fresh (.newBidi sid)) .ok ∧ (step c .fresh (.newBidi sid)).next = (c, .request sid {} false) := by
  simp [step, streamStep, hrole, hb, rej, Allowed]

/-- §4.1: a client that sent its request header reads the response to that
request's method. -/
theorem step_sentHeaders (c : ConnState) (reqFs : FieldList) :
    Allowed (step c StreamState.newRequest (.sentHeaders reqFs)) .ok ∧
      (step c StreamState.newRequest (.sentHeaders reqFs)).next =
        (c, .response { method := (valuesOf reqFs ":method").head? }) := by
  simp [step, streamStep, StreamState.newRequest, Allowed]

/-! ## Requests -/

/-- A request: its header section, its content as DATA frames, and possibly a
trailer section. -/
def requestItems (fs : FieldList) (sec : Bytes) (chunks : List Bytes) (trailer : Option (FieldList × Bytes)) :
    Items :=
  (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer)

theorem message_frames (pre : Items) (h : ∀ p ∈ pre, MessageFrame p.1) (sec : Bytes) (fs : FieldList)
    (chunks : List Bytes) (trailer : Option (FieldList × Bytes)) :
    ∀ p ∈ pre ++ (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer), MessageFrame p.1 := by
  intro p hp
  simp only [dataItems, trailerItems, List.mem_cons, List.mem_append, List.mem_map] at hp
  rcases hp with hp | rfl | ⟨d, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact h p hp
  all_goals trivial

/-- RFC 9114 §4.1, §4.1.2, §4.2, §4.3.1, §4.4, §5.2, §6.1, §7.2 (with RFC 9110
§8.6 and §6.5): every valid request can be finished. A client whose
connection history is valid (from `InitialSendState`, by `SendTransitions`)
can send any request whose header section is valid (`HttpSemantics.sectionValid`
with its own scheme rules, at most one :authority), with any content whose
length agrees with its Content-Length (absent, equal, or a CONNECT request,
which has no content), and any valid trailer section, then close the stream
(`MessageSendHistoryOk`, FIN). Any server that has not rejected the stream by
GOAWAY and knows the same schemes opens the stream and processes every frame
and the clean end with no required error. -/
theorem request_finishes (initial s : SendState) (before : List SendAction) (initOk : InitialSendState initial)
    (client : initial.role = .client) (hist : SendTransitions initial before s)
    (fs : FieldList) (sec : Bytes) (chunks : List Bytes) (trailer : Option (FieldList × Bytes))
    (valid : HttpSemantics.sectionValid .http3 .request (fun _ => false)
      (fun b => s.schemes.mandatoryAuthority (protocolBytes b)) (semanticsFields fs) = true)
    (oneAuthority : (valuesOf fs ":authority").length ≤ 1)
    (content : contentLengthOf fs = .absent ∨ contentLengthOf fs = .value (chunks.map List.length).sum ∨
      (valuesOf fs ":method").head? = some (lit "CONNECT"))
    (trailerValid : ∀ t ∈ trailer, HttpSemantics.sectionValid .http3 .trailers (fun _ => false)
      (fun _ => false) (semanticsFields t.1) = true)
    (secSize : sec.length < 2 ^ 62) (chunkSize : ∀ d ∈ chunks, d.length < 2 ^ 62)
    (trailerSize : ∀ t ∈ trailer, t.2.length < 2 ^ 62) :
    MessageSendHistoryOk .request {} (sentFrames s before (requestItems fs sec chunks trailer)) (some .fin) false ∧
    ∀ (c : ConnState) (sid : Nat), c.role = .server → isClientBidi sid = true →
      goawayCovers c.sentGoaway sid = false → c.schemes = s.schemes →
      Receives c .fresh (.newBidi sid :: ((requestItems fs sec chunks trailer).map event ++ [.finish []])) c
        (.request sid (itemsMsg .request {} (requestItems fs sec chunks trailer)) false) := by
  have role : s.role = .client := (transitions_role hist).trans client
  obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok (definedWithContent .request (valuesOf fs ":method").head? none)
    (contentLengthOf fs) (chunks.map List.length).sum (by
      rcases content with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp [definedWithContent, h])))
  have must : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority fs).must = false := by
    simp [requestHeaderCheckWith, valid]
  have may : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority fs).may = false := by
    simp [requestHeaderCheckWith]
    omega
  have hh := msgFrame_request_header {} false rfl rfl fs s.schemes.mandatoryAuthority 0 must may hcl
  have next1 : (msgFrame .request {} FrameType.headers 0 fs).2.2 =
      { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                             clStrict := strict } := by
    rw [msgFrame_next .request {} FrameType.headers 0 fs (fun _ => false) s.schemes.mandatoryAuthority, hh]
  obtain ⟨dsends, dmsg⟩ := data_sends .request s role
    { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                           clStrict := strict } chunks rfl rfl chunkSize
    (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
  have hend := endOfMessage_ok
    { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                           clStrict := strict, dataLen := 0 + (chunks.map List.length).sum }
    (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
  obtain ⟨tsends, tcomplete, tcontent⟩ := trailer_sends .request s role _ rfl rfl hend trailer trailerValid
    trailerSize
  have sends : SendsItems .request s {} (requestItems fs sec chunks trailer) := by
    refine ⟨canSend_headers s .request {} sec fs role secSize rfl (by rw [hh]) (by rw [hh]), ?_⟩
    show SendsItems .request s (msgFrame .request {} FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer)
    rw [next1]
    exact sendsItems_append .request s _ _ _ dsends (by rw [dmsg]; exact tsends)
  have final : itemsMsg .request {} (requestItems fs sec chunks trailer) =
      itemsMsg .request
        { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                               clStrict := strict, dataLen := 0 + (chunks.map List.length).sum }
        (trailerItems trailer) := by
    show itemsMsg .request (msgFrame .request {} FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer) = _
    rw [next1, itemsMsg_append, dmsg]
  have frames := message_frames [] (fun _ h => by cases h) sec fs chunks trailer
  refine ⟨history_ok .request {} initial s before _ client rfl (fun _ => rfl) (by decide) initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (frames p hp)) (by simp [requestItems]) sends
    (by rw [final]; exact tcomplete) (by rw [final]; exact tcontent), ?_⟩
  intro c sid hrole hbidi rej schemes
  have hb := step_newBidi c sid hrole hbidi rej
  refine .cons hb.1 ?_
  rw [hb.2]
  refine receives_append _ _ (request_receives c sid false s rej schemes {} _ sends frames) ?_
  refine .cons ((step_request_finish c sid _ false).mpr ⟨endErrors_nil _ ?_, rej⟩) ?_
  · rw [final]
    exact tcontent
  · rw [step_request_finish_next]
    exact .nil

/-! ## Responses -/

/-- Interim responses (§4.1, RFC 9110 §15.2), each a HEADERS frame. -/
def interimItems (interims : List (FieldList × Bytes)) : Items := interims.map fun i => (.headers i.2, i.1)

/-- §4.1: "zero or more interim HTTP responses" can be sent while the final
response has not. -/
theorem interims_send (s : SendState) (role : s.role = .server) :
    ∀ (m : MsgState) (b : Bool) (interims : List (FieldList × Bytes)), m.phase = .header b → m.tunnel = false →
      (∀ i ∈ interims, HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
        (semanticsFields i.1) = true ∧ ∃ st, statusOf i.1 = some st ∧ st < 200) →
      (∀ i ∈ interims, i.2.length < 2 ^ 62) →
      SendsItems .response s m (interimItems interims) ∧
        ∃ b', itemsMsg .response m (interimItems interims) = { m with phase := .header b' }
  | m, b, [], hp, _, _, _ => ⟨trivial, b, by show m = _; rw [← hp]⟩
  | m, b, i :: rest, hp, ht, hv, hsz => by
    obtain ⟨v, st, hst, lt⟩ := hv i List.mem_cons_self
    have e := msgFrame_interim m b hp ht i.1 s.schemes.mandatoryAuthority 0 v st hst lt
    have e' := msgFrame_interim m b hp ht i.1 (fun _ => false) 0 v st hst lt
    obtain ⟨rs, b', hb'⟩ := interims_send s role { m with phase := .header true } true rest rfl ht
      (fun j hj => hv j (List.mem_cons_of_mem _ hj)) (fun j hj => hsz j (List.mem_cons_of_mem _ hj))
    refine ⟨⟨canSend_headers s .response m i.2 i.1 role (hsz i List.mem_cons_self) ht (by rw [e]) (by rw [e]),
      ?_⟩, b', ?_⟩
    · show SendsItems .response s (msgFrame .response m FrameType.headers 0 i.1).2.2 (interimItems rest)
      rw [e']
      exact rs
    · show itemsMsg .response (msgFrame .response m FrameType.headers 0 i.1).2.2 (interimItems rest) = _
      rw [e', hb']

/-- A response: interim responses, the final response's header section, its
content as DATA frames, and possibly a trailer section. -/
def responseItems (interims : List (FieldList × Bytes)) (fs : FieldList) (sec : Bytes) (chunks : List Bytes)
    (trailer : Option (FieldList × Bytes)) : Items :=
  interimItems interims ++ (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer)

/-- RFC 9114 §4.1, §4.1.2, §4.2, §4.3.2, §4.4, §7.2 (with RFC 9110 §6.4.1,
§8.6, §15.2): every valid response can be finished. A server whose connection
history is valid can answer a request (`reqFs`) with any valid interim
responses, then any valid final response, with any content whose length agrees
with its Content-Length (absent, equal, or a response defined as having no
content), and any valid trailer section unless the response opened a CONNECT
tunnel, then close the stream (`MessageSendHistoryOk`, FIN). The client that
sent that request processes every frame and the clean end with no required
error. -/
theorem response_finishes (initial s : SendState) (before : List SendAction) (initOk : InitialSendState initial)
    (server : initial.role = .server) (hist : SendTransitions initial before s) (reqFs : FieldList)
    (interims : List (FieldList × Bytes)) (fs : FieldList) (sec : Bytes) (chunks : List Bytes)
    (trailer : Option (FieldList × Bytes)) (st : Nat)
    (interimValid : ∀ i ∈ interims, HttpSemantics.sectionValid .http3 .response (fun _ => false)
      (fun _ => false) (semanticsFields i.1) = true ∧ ∃ st, statusOf i.1 = some st ∧ st < 200)
    (valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
      (semanticsFields fs) = true)
    (hst : statusOf fs = some st) (isFinal : 200 ≤ st)
    (content : contentLengthOf fs = .absent ∨ contentLengthOf fs = .value (chunks.map List.length).sum ∨
      definedWithContent .response (valuesOf reqFs ":method").head? (some st) = some false)
    (tunnelTrailer : (valuesOf reqFs ":method").head? = some (lit "CONNECT") → st < 300 → trailer = none)
    (trailerValid : ∀ t ∈ trailer, HttpSemantics.sectionValid .http3 .trailers (fun _ => false)
      (fun _ => false) (semanticsFields t.1) = true)
    (interimSize : ∀ i ∈ interims, i.2.length < 2 ^ 62) (secSize : sec.length < 2 ^ 62)
    (chunkSize : ∀ d ∈ chunks, d.length < 2 ^ 62) (trailerSize : ∀ t ∈ trailer, t.2.length < 2 ^ 62) :
    MessageSendHistoryOk .response { method := (valuesOf reqFs ":method").head? }
      (sentFrames s before (responseItems interims fs sec chunks trailer)) (some .fin) false ∧
    ∀ c : ConnState,
      Receives c StreamState.newRequest
        (.sentHeaders reqFs :: ((responseItems interims fs sec chunks trailer).map event ++ [.finish []])) c
        (.response (itemsMsg .response { method := (valuesOf reqFs ":method").head? }
          (responseItems interims fs sec chunks trailer))) := by
  have role : s.role = .server := (transitions_role hist).trans server
  obtain ⟨isends, b', hb'⟩ := interims_send s role { method := (valuesOf reqFs ":method").head? } false
    interims rfl rfl interimValid interimSize
  obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok
    (definedWithContent .response (valuesOf reqFs ":method").head? (some st)) (contentLengthOf fs)
    (chunks.map List.length).sum content
  obtain ⟨tun, hf, htun⟩ := msgFrame_final { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
      phase := .header b' } b' rfl rfl fs s.schemes.mandatoryAuthority 0 valid st hst isFinal hcl
  have next2 : (msgFrame .response { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
      phase := .header b' } FrameType.headers 0 fs).2.2 =
      { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
        phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs } := by
    rw [msgFrame_resp_om .response _ FrameType.headers 0 fs (fun _ => false) s.schemes.mandatoryAuthority, hf]
  -- The content and the trailer section, outside or inside a tunnel.
  have tail : SendsItems .response s
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer) ∧
      (∀ b, (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).phase ≠ .header b) ∧
      ((itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).tunnel = false →
       (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).phase = .body →
       endOfMessage (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)) = ([], [])) := by
    cases tun with
    | false =>
      obtain ⟨dsends, dmsg⟩ := data_sends .response s role
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := false, finalFields := some fs }
        chunks rfl rfl chunkSize (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
      have hend := endOfMessage_ok
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := false, finalFields := some fs,
          dataLen := 0 + (chunks.map List.length).sum }
        (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
      obtain ⟨tsends, tcomplete, tcontent⟩ := trailer_sends .response s role _ rfl rfl hend trailer trailerValid
        trailerSize
      refine ⟨sendsItems_append .response s _ _ _ dsends (by rw [dmsg]; exact tsends), ?_, ?_⟩
      · rw [itemsMsg_append, dmsg]
        exact tcomplete
      · rw [itemsMsg_append, dmsg]
        exact tcontent
    | true =>
      obtain ⟨connect, below⟩ := htun rfl
      have none := tunnelTrailer connect below
      subst none
      obtain ⟨dsends, dmsg⟩ := tunnel_data_sends .response s role
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := true, finalFields := some fs }
        chunks rfl chunkSize
      have nil : trailerItems none = [] := rfl
      rw [nil, List.append_nil, dmsg]
      refine ⟨dsends, fun b h => ?_, fun h => ?_⟩ <;> simp at h
  have sends : SendsItems .response s { method := (valuesOf reqFs ":method").head? }
      (responseItems interims fs sec chunks trailer) := by
    refine sendsItems_append .response s _ _ _ isends ?_
    rw [hb']
    refine ⟨canSend_headers s .response _ sec fs role secSize rfl (by rw [hf]) (by rw [hf]), ?_⟩
    show SendsItems .response s (msgFrame .response _ FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer)
    rw [next2]
    exact tail.1
  have final : itemsMsg .response { method := (valuesOf reqFs ":method").head? }
      (responseItems interims fs sec chunks trailer) =
      itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer) := by
    unfold responseItems
    rw [itemsMsg_append, hb']
    show itemsMsg .response (msgFrame .response _ FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer) = _
    rw [next2]
  have frames := message_frames (interimItems interims)
    (fun p hp => by
      simp only [interimItems, List.mem_map] at hp
      obtain ⟨i, -, rfl⟩ := hp
      trivial) sec fs chunks trailer
  refine ⟨history_ok .response _ initial s before _ server rfl (fun h => by cases h) (by decide) initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (frames p hp)) (by simp [responseItems]) sends
    (by rw [final]; exact tail.2.1) (by rw [final]; exact tail.2.2), ?_⟩
  intro c
  have hs := step_sentHeaders c reqFs
  refine .cons hs.1 ?_
  rw [hs.2]
  refine receives_append _ _ (response_receives c s _ _ sends frames) ?_
  refine .cons ((step_response_finish c _).mpr ⟨?_, endErrors_nil _ ?_⟩) ?_
  · rw [final]
    exact tail.2.1
  · rw [final]
    exact tail.2.2
  · rw [step_response_finish_next]
    exact .nil

/-! ## The premises hold -/

/-- A POST with five octets of content in two DATA frames and a trailer
section. -/
def postFields : FieldList :=
  [(lit ":method", lit "POST"), (lit ":scheme", lit "https"), (lit ":authority", lit "example.com"),
   (lit ":path", lit "/upload"), (lit "content-length", lit "5")]

def postChunks : List Bytes := [lit "he", lit "llo"]

def postTrailer : FieldList := [(lit "x-checksum", lit "1")]

/-- A CONNECT request (§4.4): no :scheme or :path, an authority-form
:authority. -/
def connectFields : FieldList := [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443")]

/-- An interim 103 response, then 200 with five octets of content and a
trailer section. -/
def earlyHints : FieldList := [(lit ":status", lit "103"), (lit "link", lit "</style.css>; rel=preload")]

/-- The GET of `exchange_satisfies`, the POST, and the CONNECT can each be
finished from the client's start of the connection; the 200 to the GET, the
103 then 200 to the POST, and the 200 to the CONNECT (a tunnel carrying data)
can each be finished by the server. -/
theorem premises_hold :
    (MessageSendHistoryOk .request {} (sentFrames clientStarted startup (requestItems reqFields reqSection [] none))
      (some .fin) false) ∧
    (MessageSendHistoryOk .request {}
      (sentFrames clientStarted startup (requestItems postFields reqSection postChunks (some (postTrailer, []))))
      (some .fin) false) ∧
    (MessageSendHistoryOk .request {}
      (sentFrames clientStarted startup (requestItems connectFields reqSection [lit "tunnel data"] none))
      (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf reqFields ":method").head? }
      (sentFrames serverStarted startup (responseItems [] respFields respSection [body] none)) (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf postFields ":method").head? }
      (sentFrames serverStarted startup
        (responseItems [(earlyHints, [])] respFields respSection postChunks (some (postTrailer, []))))
      (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf connectFields ":method").head? }
      (sentFrames serverStarted startup
        (responseItems [] [(lit ":status", lit "200")] respSection [lit "tunnel data"] none))
      (some .fin) false) := by
  refine ⟨(request_finishes clientFresh clientStarted startup (initial _) rfl client_startup reqFields reqSection
      [] none (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (fun _ h => by cases h)
      (by decide +kernel) (fun _ h => by cases h) (fun _ h => by cases h)).1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (request_finishes clientFresh clientStarted startup (initial _) rfl client_startup postFields reqSection
      postChunks (some (postTrailer, [])) (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inl (by decide +kernel))) (fun t h => by cases h; decide +kernel) (by decide +kernel)
      (fun d h => by simp [postChunks] at h; rcases h with rfl | rfl <;> decide +kernel)
      (fun t h => by cases h; decide)).1
  · exact (request_finishes clientFresh clientStarted startup (initial _) rfl client_startup connectFields
      reqSection [lit "tunnel data"] none (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inr (by decide +kernel))) (fun _ h => by cases h) (by decide +kernel)
      (fun d h => by simp at h; subst h; decide +kernel) (fun _ h => by cases h)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup reqFields [] respFields
      respSection [body] none 200 (fun _ h => by cases h) (by decide +kernel) (by decide +kernel) (by decide)
      (Or.inr (Or.inl (by decide +kernel))) (fun h => absurd h (by decide +kernel)) (fun _ h => by cases h)
      (fun _ h => by cases h) (by decide +kernel) (fun d h => by simp at h; subst h; decide +kernel)
      (fun _ h => by cases h)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup postFields
      [(earlyHints, [])] respFields respSection postChunks (some (postTrailer, [])) 200
      (fun i h => by simp at h; subst h; exact ⟨by decide +kernel, 103, by decide +kernel, by decide⟩)
      (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (Or.inl (by decide +kernel)))
      (fun h => absurd h (by decide +kernel)) (fun t h => by cases h; decide +kernel)
      (fun i h => by simp at h; subst h; decide) (by decide +kernel)
      (fun d h => by simp [postChunks] at h; rcases h with rfl | rfl <;> decide +kernel)
      (fun t h => by cases h; decide)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup connectFields []
      [(lit ":status", lit "200")] respSection [lit "tunnel data"] none 200 (fun _ h => by cases h)
      (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (Or.inr (by decide +kernel)))
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (by decide +kernel)
      (fun d h => by simp at h; subst h; decide +kernel) (fun _ h => by cases h)).1

/-! ## A request can be started whatever schemes the sender knows -/

/-- The scheme rules enter a request's validity only through whether its
scheme has a mandatory authority (RFC 9114 §4.3.1). -/
theorem requestPseudo_congr (v : HttpSemantics.Version) (om₁ om₂ : HttpSemantics.Bytes → Bool)
    (fs : List HttpSemantics.Field)
    (h : ∀ sc, HttpSemantics.evaluatedValues fs (HttpSemantics.ascii ":scheme") = [sc] →
      HttpSemantics.authorityMandatory om₁ sc = HttpSemantics.authorityMandatory om₂ sc) :
    HttpSemantics.requestPseudo v om₁ fs = HttpSemantics.requestPseudo v om₂ fs := by
  unfold HttpSemantics.requestPseudo
  dsimp only
  split
  · split
    · rfl
    · split
      · rename_i sc p hs _
        rw [h sc hs]
      · rfl
  · rfl

/-- A GET over https is a valid request whatever extension schemes the sender
knows (§4.3.1): https has a mandatory authority anyway. -/
theorem get_valid (om : Bytes → Bool) :
    HttpSemantics.sectionValid .http3 .request (fun _ => false)
      (fun (b : HttpSemantics.Bytes) => om (protocolBytes b)) (semanticsFields reqFields) = true := by
  have base : HttpSemantics.sectionValid .http3 .request (fun _ => false) (fun _ => false)
      (semanticsFields reqFields) = true := by decide +kernel
  have https : HttpSemantics.httpScheme (HttpSemantics.ascii "https") = true := by decide +kernel
  have hs : HttpSemantics.evaluatedValues (semanticsFields reqFields) (HttpSemantics.ascii ":scheme") =
      [HttpSemantics.ascii "https"] := by decide +kernel
  simp only [HttpSemantics.sectionValid] at base ⊢
  rw [requestPseudo_congr .http3 (fun b => om (protocolBytes b)) (fun _ => false) _ (fun sc h => by
    rw [hs] at h
    cases h
    simp [HttpSemantics.authorityMandatory, https])]
  exact base

/-! ## Never stuck: every message a sender has started can be finished -/

/-- The message state allows a clean end (FIN), as `MessageSendHistoryOk`
asks. -/
def FinOk (m : MsgState) : Prop :=
  (∀ b, m.phase ≠ .header b) ∧ (m.tunnel = false → m.phase = .body → endOfMessage m = ([], []))

/-- What every message state a sender reaches satisfies: before the header
section there is no content and no tunnel, a tunnel is only ever inside the
content (§4.4), and the content never passes the Content-Length (§4.1.2). -/
def Reachable (m : MsgState) : Prop :=
  (∀ b, m.phase = .header b → m.dataLen = 0 ∧ m.tunnel = false) ∧
  (m.tunnel = true → m.phase = .body) ∧
  (∀ n, m.contentLength = some n → m.dataLen ≤ n)

theorem msgFrame_in_tunnel (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om : Bytes → Bool)
    (ht : m.tunnel = true) : (msgFrame k m t len fs om).2.2 = m := by
  unfold msgFrame
  simp only [ht, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

theorem headerSection_next (k : MsgKind) (m : MsgState) (fs : FieldList) (om : Bytes → Bool) :
    (headerSection k m fs om).2.2.dataLen = m.dataLen ∧
    ((headerSection k m fs om).2.2.tunnel = true →
      (headerSection k m fs om).2.2.phase = .body ∨ m.tunnel = true) ∧
    (∀ b, (headerSection k m fs om).2.2.phase = .header b → (headerSection k m fs om).2.2.tunnel = m.tunnel) := by
  unfold headerSection
  cases k <;> dsimp only <;> (repeat' split) <;> simp_all

theorem reachable_step (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om : Bytes → Bool)
    (h1 : (msgFrame k m t len fs om).1 = []) (h2 : (msgFrame k m t len fs om).2.1 = []) (r : Reachable m) :
    Reachable (msgFrame k m t len fs om).2.2 := by
  obtain ⟨rh, rt, rc⟩ := r
  cases ht : m.tunnel
  · by_cases hd : t = FrameType.data
    · subst hd
      cases hp : m.phase with
      | header b => cases b <;> simp [msgFrame, ht, hp, FrameType.data] at h1
      | body =>
        rw [msgFrame_data_body k m len fs om ht hp] at h2 ⊢
        refine ⟨fun b h => (by simp [hp] at h), fun h => (by simp [ht] at h), fun n hn => ?_⟩
        simp only at hn ⊢
        rw [hn] at h2
        simp [errIf] at h2
        omega
      | trailers => simp [msgFrame, ht, hp, FrameType.data] at h1
    · by_cases hh : t = FrameType.headers
      · subst hh
        cases hp : m.phase with
        | header b =>
          have e : msgFrame k m FrameType.headers len fs om = headerSection k m fs om := by
            simp [msgFrame, ht, hp, FrameType.headers, FrameType.data]
          rw [e]
          obtain ⟨d, tb, ph⟩ := headerSection_next k m fs om
          have d0 := (rh b hp).1
          refine ⟨fun b' h => ⟨by rw [d, d0], by rw [ph b' h, ht]⟩, fun h => ?_,
            fun n _ => by rw [d, d0]; exact Nat.zero_le _⟩
          rcases tb h with h' | h'
          · exact h'
          · rw [ht] at h'
            cases h'
        | body =>
          have e : (msgFrame k m FrameType.headers len fs om).2.2 = { m with phase := .trailers } := by
            simp [msgFrame, ht, hp, FrameType.headers, FrameType.data]
          rw [e]
          exact ⟨fun b h => (by cases h), fun h => (by simp [ht] at h), fun n hn => rc n hn⟩
        | trailers =>
          simp [msgFrame, ht, hp, FrameType.headers, FrameType.data] at h1
      · have e : (msgFrame k m t len fs om).2.2 = m := by
          have hd' : (t == FrameType.data) = false := by simp [hd]
          have hh' : (t == FrameType.headers) = false := by simp [hh]
          simp [msgFrame, ht, hd', hh']
        rw [e]
        exact ⟨rh, rt, rc⟩
  · rw [msgFrame_in_tunnel k m t len fs om ht]
    exact ⟨rh, rt, rc⟩

theorem reachable_items (k : MsgKind) (s : SendState) :
    ∀ (m : MsgState) (items : Items), SendsItems k s m items → Reachable m → Reachable (itemsMsg k m items)
  | _, [], _, r => r
  | m, (f, fs) :: rest, hs, r => by
    have can := hs.1
    have next := reachable_step k m f.type f.dataLen fs s.schemes.mandatoryAuthority can.2.2.2.2.2.2.1
      can.2.2.2.2.2.2.2.1 r
    rw [msgFrame_next k m f.type f.dataLen fs s.schemes.mandatoryAuthority (fun _ => false)] at next
    exact reachable_items k s _ rest hs.2 next

/-- The longest DATA payload a frame can carry (RFC 9000 §16). -/
def maxChunk : Nat := 2 ^ 62 - 1

theorem maxChunk_lt : maxChunk < 2 ^ 62 := by unfold maxChunk; decide

theorem maxChunk_pos : 0 < maxChunk := by unfold maxChunk; decide

/-- Content of `x` octets as DATA frames each short enough to send. -/
def fill (x : Nat) : List Bytes :=
  List.replicate (x / maxChunk) (List.replicate maxChunk 0) ++ [List.replicate (x % maxChunk) 0]

theorem fill_ok (x : Nat) : ((fill x).map List.length).sum = x ∧ ∀ d ∈ fill x, d.length < 2 ^ 62 := by
  constructor
  · have h := Nat.div_add_mod' x maxChunk
    simpa only [fill, List.map_append, List.map_replicate, List.length_replicate, List.map_cons, List.map_nil,
      List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul, Nat.add_zero] using h
  · intro d hd
    simp only [fill, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    have lt := maxChunk_lt
    rcases hd with ⟨-, rfl⟩ | rfl
    · rw [List.length_replicate]
      exact lt
    · rw [List.length_replicate]
      have := Nat.mod_lt x maxChunk_pos
      omega

/-- The sender's role for a message kind (§6.1, §6.2.2). -/
def SenderRole (k : MsgKind) (s : SendState) : Prop :=
  match k with
  | .request => s.role = .client
  | .response | .push => s.role = .server

/-- RFC 9114 §4.1: from every message state a sender reaches, the message can
still be finished with DATA and HEADERS frames the rules allow: a header
section if none was sent (a GET over https for a request, whatever schemes the
sender knows; a 200 for a response), the rest of the content its
Content-Length declares, and nothing more otherwise. -/
theorem can_finish (k : MsgKind) (s : SendState) (role : SenderRole k s) (hk : k ≠ .push)
    (m : MsgState) (r : Reachable m) :
    ∃ items : Items, (∀ p ∈ items, MessageFrame p.1) ∧ SendsItems k s m items ∧ FinOk (itemsMsg k m items) := by
  obtain ⟨rh, rt, rc⟩ := r
  cases ht : m.tunnel
  · cases hp : m.phase with
    | header b =>
      cases k with
      | push => exact absurd rfl hk
      | request =>
        have must : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority reqFields).must = false := by
          simp [requestHeaderCheckWith, get_valid]
        have may : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority reqFields).may = false := by
          simp only [requestHeaderCheckWith]
          decide +kernel
        have hcl : contentLengthRule (definedWithContent .request (valuesOf reqFields ":method").head? none)
            (contentLengthOf reqFields) = ({}, none, false) := by decide +kernel
        have e := msgFrame_request_header m b hp ht reqFields s.schemes.mandatoryAuthority 0 must may hcl
        refine ⟨[(.headers reqSection, reqFields)], fun p hp => by simp at hp; subst hp; trivial,
          ⟨canSend_headers s .request m reqSection reqFields role (by decide +kernel) ht (by rw [e]) (by rw [e]),
            trivial⟩, ?_⟩
        show FinOk (msgFrame .request m FrameType.headers 0 reqFields).2.2
        rw [msgFrame_next .request m FrameType.headers 0 reqFields (fun _ => false) s.schemes.mandatoryAuthority, e]
        exact ⟨fun b h => (by cases h), fun _ _ => rfl⟩
      | response =>
        have valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
            (semanticsFields [(lit ":status", lit "200")]) = true := by decide +kernel
        obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok (definedWithContent .response m.method (some 200))
          (contentLengthOf [(lit ":status", lit "200")]) 0 (Or.inl (by decide +kernel))
        obtain ⟨tun, e, -⟩ := msgFrame_final m b hp ht [(lit ":status", lit "200")] s.schemes.mandatoryAuthority 0
          valid 200 (by decide +kernel) (by decide) hcl
        refine ⟨[(.headers respSection, [(lit ":status", lit "200")])], fun p hp => by simp at hp; subst hp; trivial,
          ⟨canSend_headers s .response m respSection _ role (by decide +kernel) ht (by rw [e]) (by rw [e]),
            trivial⟩, ?_⟩
        show FinOk (msgFrame .response m FrameType.headers 0 [(lit ":status", lit "200")]).2.2
        rw [msgFrame_resp_om .response m FrameType.headers 0 _ (fun _ => false) s.schemes.mandatoryAuthority, e]
        refine ⟨fun b h => (by cases h), fun _ _ => endOfMessage_ok _ (fun n hn => ?_)⟩
        have := hlen n hn
        simp only at this ⊢
        rw [(rh b hp).1, this]
    | body =>
      cases hc : m.contentLength with
      | none =>
        refine ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, hp] at h), fun _ _ => ?_⟩
        exact endOfMessage_ok _ (fun n hn => by simp [itemsMsg, hc] at hn)
      | some n =>
        obtain ⟨sum, size⟩ := fill_ok (n - m.dataLen)
        have le := rc n hc
        obtain ⟨dsends, dmsg⟩ := data_sends k s role m (fill (n - m.dataLen)) ht hp size
          (fun n' hn' => by rw [hc] at hn'; cases hn'; rw [sum]; omega)
        refine ⟨dataItems (fill (n - m.dataLen)), fun p hp => ?_, dsends, ?_⟩
        · simp only [dataItems, List.mem_map] at hp
          obtain ⟨d, -, rfl⟩ := hp
          trivial
        · rw [dmsg]
          refine ⟨fun b h => (by simp [hp] at h), fun _ _ => endOfMessage_ok _ (fun n' hn' => ?_)⟩
          simp only [hc, Option.some.injEq] at hn'
          subst hn'
          simp only [sum]
          omega
    | trailers =>
      exact ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, hp] at h),
        fun _ h => (by simp [itemsMsg, hp] at h)⟩
  · exact ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, rt ht] at h),
      fun h => (by simp [itemsMsg, ht] at h)⟩

/-- RFC 9114 §4.1 never stuck, for requests and responses: whatever DATA and
HEADERS frames a sender has sent on a request stream under the rules, it can
send more frames the rules allow and close the stream cleanly, and the whole is
a valid sending history (`MessageSendHistoryOk`). -/
theorem message_never_stuck (k : MsgKind) (init : MsgState) (initial s : SendState)
    (before : List SendAction) (role : SenderRole k initial) (hk : k ≠ .push)
    (hinit : init = { method := init.method }) (hreq : k = .request → init.method = none)
    (initOk : InitialSendState initial) (hist : SendTransitions initial before s)
    (items : Items) (frames : ∀ p ∈ items, MessageFrame p.1) (sends : SendsItems k s init items) :
    ∃ more : Items, MessageSendHistoryOk k init (sentFrames s before (items ++ more)) (some .fin) false := by
  have sRole : SenderRole k s := by
    have := transitions_role hist
    cases k <;> simp only [SenderRole] at role ⊢ <;> rw [this] <;> exact role
  have r0 : Reachable init := by
    rw [hinit]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), fun _ h => by cases h⟩
  obtain ⟨more, mf, msends, fin⟩ := can_finish k s sRole hk _ (reachable_items k s init items sends r0)
  have all : ∀ p ∈ items ++ more, MessageFrame p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact frames p h
    · exact mf p h
  rw [← itemsMsg_append] at fin
  refine ⟨more, history_ok k init initial s before (items ++ more)
    (by cases k <;> exact role) hinit hreq hk initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (all p hp)) ?_ (sendsItems_append k s init items more sends msends)
    fin.1 fin.2⟩
  intro h
  have hp : (itemsMsg k init (items ++ more)).phase = .header false := by
    rw [h]
    show init.phase = .header false
    rw [hinit]
  exact fin.1 false hp

end Http3Spec.Properties.Message

end
