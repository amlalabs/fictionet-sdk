import Http1Reference.Decoder
import Http1Reference.Encoder

/-!
# The configuration the reference codec is proved for (decision 4 of the plan)

`RefConfig cfg server` is the strict profile: every leniency RFC 9112 offers a
recipient is turned down, except the ones the RFC asks for (a server ignores one
empty line before a request-line, RFC 9112 2.2; a user agent replaces obs-fold,
5.2). The limits, `maxContent`, the field definitions, the known status codes,
the keep-alive choice and the number of empty lines a client discards before a
status-line are free.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- The strict profile, for a server or for a client. -/
structure RefConfig (cfg : DecoderConfig) (server : Bool) : Prop where
  /-- Lines end in CRLF only (RFC 9112 2.2). -/
  lf : cfg.choices.lfAlone = false
  /-- A bare CR makes the element invalid (RFC 9112 2.2). -/
  cr : cfg.choices.bareCR = .reject
  /-- Start-lines are parsed strictly (RFC 9112 3, 4). -/
  lenient : cfg.choices.lenientStartLine = false
  /-- Whitespace between the start-line and the first field is rejected
  (RFC 9112 2.2). -/
  ws : cfg.choices.wsAfterStartLine = .reject
  /-- NUL and other control characters in a field value are rejected
  (RFC 9110 5.5). -/
  nul : cfg.choices.nul = .reject
  ctl : cfg.choices.otherCtl = .reject
  /-- Content-Length with Transfer-Encoding is an error (RFC 9112 6.1, 6.3). -/
  clte : cfg.choices.bothClTe = .reject
  /-- A repeated Content-Length is rejected (RFC 9110 8.6). -/
  repeated : cfg.choices.repeatedCl = .reject
  /-- A response whose Transfer-Encoding does not parse is an error
  (RFC 9112 6.3 item 4, 9.5). -/
  invalidTe : cfg.choices.invalidTeUntilClose = false
  /-- A server rejects obs-fold; a user agent replaces it (RFC 9112 5.2). -/
  fold : cfg.choices.obsFold = if server then .reject else .replaceWithSP
  /-- A server ignores one empty line before a request-line (RFC 9112 2.2); a
  client reads no request-line. -/
  empties : cfg.choices.emptyLinesBeforeRequest = if server then 1 else 0
  /-- A server decodes chunked (RFC 9112 6.1). -/
  chunked : server = true →
    ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true
  /-- A server supports request-lines of 8000 octets (RFC 9112 3): a
  request-line is a method, SP, a target, SP and eight octets of version, so a
  method or a target in one of 8000 octets has at most 7989. -/
  requestLines : server = true → 7989 ≤ cfg.limits.maxTarget ∧ 7989 ≤ cfg.limits.maxMethod

/-- The strict choices of a server. -/
def serverChoices : Choices :=
  { lfAlone := false, bareCR := .reject, emptyLinesBeforeRequest := 1,
    emptyLinesBeforeResponse := 0, lenientStartLine := false, wsAfterStartLine := .reject,
    obsFold := .reject, nul := .reject, otherCtl := .reject, bothClTe := .reject,
    repeatedCl := .reject, invalidTeUntilClose := false, honorKeepAlive := true,
    maxContent := 1048576 }

/-- The strict choices of a client. -/
def clientChoices : Choices :=
  { serverChoices with emptyLinesBeforeRequest := 0, obsFold := .replaceWithSP }

/-- Field definitions beyond the ones the spec knows: none. -/
def plainDefs : FieldDefs :=
  { listBased := fun _ => false, mergeable := fun _ => false, merge := fun _ _ _ _ => False }

/-- A server with realistic limits: 8000 octets of request-target and of method,
64 KiB of header section and of trailer section, 8 KiB a field line, 1 MiB of
content; chunked understood. -/
def serverConfig : DecoderConfig :=
  { limits := ⟨8000, 65536, 8000, 65536, 8192⟩
    choices := serverChoices
    understood := fun tc => isChunked tc && tc.params.isEmpty
    defs := plainDefs
    knownStatus := fun _ => false
    fieldLimit := { maxFieldLine := 8192, ignorable := fun _ => false } }

/-- A client with the same profile. -/
def clientConfig : DecoderConfig :=
  { serverConfig with
    choices := clientChoices
    knownStatus := fun c => decide (c = 200 ∨ c = 204 ∨ c = 304 ∨ c = 404) }

theorem serverConfig_ok : RefConfig serverConfig true where
  lf := rfl
  cr := rfl
  lenient := rfl
  ws := rfl
  nul := rfl
  ctl := rfl
  clte := rfl
  repeated := rfl
  invalidTe := rfl
  fold := rfl
  empties := rfl
  chunked := by
    intro _ tc hc hp
    simp [serverConfig, hc, hp]
  requestLines := by
    intro _
    simp [serverConfig]

theorem clientConfig_ok : RefConfig clientConfig false where
  lf := rfl
  cr := rfl
  lenient := rfl
  ws := rfl
  nul := rfl
  ctl := rfl
  clte := rfl
  repeated := rfl
  invalidTe := rfl
  fold := rfl
  empties := rfl
  chunked := by
    intro h
    cases h
  requestLines := by
    intro h
    cases h

end Http1Spec.Ref
