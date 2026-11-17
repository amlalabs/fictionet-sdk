import Http1Reference.Client
import Http1Reference.ClientOk5

/-!
# The client decoder's reports are the ones the spec allows

The statements the decoder fields of `CodecObligations` rest on, for the verdict
functions of `Client.lean`.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## The reports are the ones the spec allows -/

/-- The profile of choices of the strict client (decision 4 of the plan). -/
structure StrictClient (ch : Choices) : Prop extends StrictLines ch where
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .replaceWithSP
  clte : ch.bothClTe = .reject
  repeated : ch.repeatedCl = .reject
  invalidTe : ch.invalidTeUntilClose = false
  noRequestLines : ch.emptyLinesBeforeRequest = 0

/-- The parts of the profile the report proofs use (`ClientOk4.lean`). -/
theorem StrictClient.profile {ch : Choices} (h : StrictClient ch) : ClientFacts.Profile ch :=
  ⟨h.toStrictLines, h.lenient, h.fold, h.repeated, h.noRequestLines⟩

/-- The spec lets each obs-fold become any number of SP, so a response head can
decode in several ways. All of them have the status-line and the head end the
function finds, and the function's fields are one of them. -/
theorem respHeadDecodes_iff (ch : Choices) (h : StrictClient ch) (input : Bytes) :
    (∃ sl fs ah, respHeadDecodes ch input sl fs ah) ↔
      ∃ start fls ah sl fs, headOf ch false input = .complete start fls ah ∧
        parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs := by
  exact ClientFacts.respHeadDecodes_iff' ch h.toStrictLines h.lenient input

theorem respHeadDecodes_of (ch : Choices) (h : StrictClient ch) (input start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field)
    (hh : headOf ch false input = .complete start fls ah) (hs : parseStatusLine start = some sl)
    (hf : parseFieldsFold fls = some fs) : respHeadDecodes ch input sl fs ah := by
  exact ClientFacts.respHeadDecodes_of' ch h.toStrictLines h.lenient input start fls ah sl fs hh hs hf

/-- Every way the head decodes frames the body the same way: the same error, or
the same kind up to the SP inside quoted coding parameters (the names of the
codings, their number, the length and whether the body is chunked agree). -/
theorem respFraming_agree (ch : Choices) (h : StrictClient ch) (method input : Bytes)
    (sl sl' : StatusLine) (fs fs' : List Field) (ah ah' : Bytes)
    (h1 : respHeadDecodes ch input sl fs ah) (h2 : respHeadDecodes ch input sl' fs' ah') :
    sl' = sl ∧ ah' = ah ∧
      (∀ e, framingF ch ⟨false, method, sl.code, fs⟩ = .error e ↔
        framingF ch ⟨false, method, sl.code, fs'⟩ = .error e) ∧
      (∀ k k', framingF ch ⟨false, method, sl.code, fs⟩ = .ok k →
        framingF ch ⟨false, method, sl.code, fs'⟩ = .ok k' →
        headOnly k' = headOnly k ∧ toClose k' = toClose k ∧
          (∀ n, k = .length n ↔ k' = .length n) ∧
          ((∃ o, k = .chunked o) ↔ ∃ o, k' = .chunked o) ∧
          (k = .tunnel ↔ k' = .tunnel) ∧ (k = .switched ↔ k' = .switched)) := by
  obtain ⟨e1, e2, start, fls, -, -, f1, f2⟩ :=
    ClientFacts.respHeadDecodes_same ch h.toStrictLines h.lenient input sl sl' fs fs' ah ah' h1 h2
  have ha := ClientFacts.recvFieldSection_agree ch h.toStrictLines fls fs fs' f1 f2
  exact ⟨e1, e2, ClientFacts.framingF_agree ch method sl.code ha⟩

/-- FALSE AS STATED (`responseOpen_ok_false` below): a client that gave up on an
unfinished head longer than `cfg.limits.maxHeader` reports `rejectedResponse none`
and closes, and no `seen` with that report is covered when the stream has ended
(`conn ≠ .open`): `abort` needs an open connection or a complete response.
`responseOpen_ok_readTo` is the repaired statement, proved.

Each report is right. One that waits: for its octets, while the connection is
open. One that ends the response: for its octets, however the stream then ends.
One that stops and closes: for the octets read when it stopped (`seen`),
however the stream then ends; and it is the report on those octets. -/
theorem responseOpen_ok (cfg : DecoderConfig) (h : StrictClient cfg.choices) (method : Bytes)
    (requestFields : List Field) (p : Bytes) :
    match (responseOpen cfg method p).stop with
    | none => ResponseReportOk cfg method requestFields p .open (responseOpen cfg method p)
    | some .close => ∃ seen, seen <+: p ∧ responseOpen cfg method seen = responseOpen cfg method p ∧
        ∀ conn, ResponseReportOk cfg method requestFields seen conn (responseOpen cfg method p)
    | some _ => ∀ conn, ResponseReportOk cfg method requestFields p conn
        (responseOpen cfg method p) := by
  sorry

/-- `responseOpen_ok` repaired, in the form `ReadTo` asks for. A report that
stops and closes is right for its octets however the stream then ends; or, when
the client gave up on an unfinished head, for the octets before the last one
read, with the connection open. -/
theorem responseOpen_ok_readTo (cfg : DecoderConfig) (h : StrictClient cfg.choices)
    (method : Bytes) (requestFields : List Field) (p : Bytes) :
    match (responseOpen cfg method p).stop with
    | none => ResponseReportOk cfg method requestFields p .open (responseOpen cfg method p)
    | some .close =>
      (∀ conn, ResponseReportOk cfg method requestFields p conn (responseOpen cfg method p)) ∨
      (∃ seen more, more ≠ [] ∧ p = seen ++ more ∧
        ResponseReportOk cfg method requestFields seen .open (responseOpen cfg method p))
    | some _ => ∀ conn, ResponseReportOk cfg method requestFields p conn
        (responseOpen cfg method p) :=
  ClientFacts.responseOpen_ok_readTo cfg h.profile method requestFields p

/-- A client configuration that holds no head octets at all. -/
def giveUpConfig : DecoderConfig where
  limits := ⟨0, 0, 0, 0, 0⟩
  choices := ⟨false, .reject, 0, 0, false, .reject, .replaceWithSP, .reject, .reject, .reject,
    .reject, false, false, 0⟩
  understood := fun _ => true
  defs := ⟨fun _ => false, fun _ => false, fun _ _ _ _ => True, fun _ => false⟩
  knownStatus := fun _ => true
  fieldLimit := ⟨0, fun _ => false, none⟩

theorem giveUpConfig_strict : StrictClient giveUpConfig.choices where
  lf := rfl
  cr := rfl
  ws := rfl
  nul := rfl
  ctl := rfl
  lenient := rfl
  fold := rfl
  clte := rfl
  repeated := rfl
  invalidTe := rfl
  noRequestLines := rfl

/-- `responseOpen_ok` is false: with `maxHeader = 0` and the one octet `A` read,
the client gives up, and that report is not allowed once the stream has ended. -/
theorem responseOpen_ok_false :
    ¬ ∀ (cfg : DecoderConfig) (_ : StrictClient cfg.choices) (method : Bytes)
      (requestFields : List Field) (p : Bytes),
      match (responseOpen cfg method p).stop with
      | none => ResponseReportOk cfg method requestFields p .open (responseOpen cfg method p)
      | some .close => ∃ seen, seen <+: p ∧
          responseOpen cfg method seen = responseOpen cfg method p ∧
          ∀ conn, ResponseReportOk cfg method requestFields seen conn (responseOpen cfg method p)
      | some _ => ∀ conn, ResponseReportOk cfg method requestFields p conn
          (responseOpen cfg method p) := by
  intro H
  have h := H giveUpConfig giveUpConfig_strict [] [] [0x41]
  have e : responseOpen giveUpConfig [] [0x41] = ⟨[.rejectedResponse none], some .close⟩ := rfl
  rw [e] at h
  obtain ⟨seen, ⟨t, ht⟩, -, hall⟩ := h
  have hnc : ∀ start fls ah,
      headOf giveUpConfig.choices false seen ≠ .complete start fls ah := by
    intro start fls ah hh
    have h2 := headOf_complete_append giveUpConfig.choices false seen t start fls ah hh
    rw [ht] at h2
    have h3 : headOf giveUpConfig.choices false [0x41] = .inStart [0x41] := rfl
    rw [h3] at h2
    cases h2
  exact ClientFacts.giveUp_not_ok giveUpConfig giveUpConfig_strict.profile [] [] seen hnc .closed
    (by simp) (hall .closed)

/-- The report at the end of the stream is right. -/
theorem responseEnd_ok (cfg : DecoderConfig) (h : StrictClient cfg.choices) (method : Bytes)
    (requestFields : List Field) (p : Bytes) (conn : ConnEnd) (hc : conn ≠ .open)
    (hw : (responseOpen cfg method p).stop = none) :
    ResponseReportOk cfg method requestFields p conn (responseEnd cfg method p) := by
  exact ClientFacts.responseEnd_ok' cfg h.profile method requestFields p conn hc hw

/-- A response that ended stays the same response when more octets follow: they
are what comes after it. -/
theorem responseOpen_stop_append (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (a : After) (h : (responseOpen cfg method p).stop = some a) (ha : a ≠ .close) :
    responseOpen cfg method (p ++ more) =
      ⟨(responseOpen cfg method p).events, some (afterAppend more a)⟩ := by
  exact ClientFacts.responseOpen_stop_append' cfg method p more a h ha

/-- Reading more octets of an unfinished response only adds events; content may
be cut differently. -/
theorem responseOpen_grows (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (h : (responseOpen cfg method p).stop = none) :
    EventsGrow (responseOpen cfg method p).events (responseOpen cfg method (p ++ more)).events := by
  exact ClientFacts.responseOpen_grows' cfg method p more h

end Http1Spec.Ref
