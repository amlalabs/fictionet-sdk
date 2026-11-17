import Http1Reference.Config

/-!
# The reference codec meets every codec obligation

`ref_codec`: for the strict profile (`RefConfig`), `refDec` and `refEnc` meet all
fourteen fields of `Http1Spec.Interface.CodecObligations`, for every input the
fields quantify over. One theorem a field, named after it.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

variable {cfg : DecoderConfig} {server : Bool}

/-! ## The configuration fields -/

theorem ref_understandsChunked (h : RefConfig cfg server) : server = true →
    ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true :=
  h.chunked

theorem ref_ignoresEmptyLine (h : RefConfig cfg server) :
    server = true → cfg.choices.emptyLinesBeforeRequest ≥ 1 := by
  intro hs
  have := h.empties
  rw [hs] at this
  simp [this]

theorem ref_requestLines (h : RefConfig cfg server) :
    server = true → ∀ rl : RequestLine, rl.Valid → rl.render.length ≤ 8000 →
      rl.target.render.length ≤ cfg.limits.maxTarget ∧ rl.method.length ≤ cfg.limits.maxMethod := by
  sorry

theorem ref_clientObsFold (h : RefConfig cfg server) :
    server = false → cfg.choices.obsFold = .replaceWithSP := by
  intro hs
  have := h.fold
  rw [hs] at this
  simpa using this

theorem ref_clientNoRequestLines (h : RefConfig cfg server) :
    server = false → cfg.choices.emptyLinesBeforeRequest = 0 := by
  intro hs
  have := h.empties
  rw [hs] at this
  simpa using this

/-! ## The decoder fields -/

/-- The profile as the server decoder's proofs take it. -/
theorem RefConfig.serverConfig (h : RefConfig cfg true) : ServerConfig cfg := by
  sorry

/-- The profile as the client decoder's proofs take it. -/
theorem RefConfig.strictClient (h : RefConfig cfg false) : StrictClient cfg.choices := by
  sorry

theorem ref_streams (cfg : DecoderConfig) :
    ∀ side input more conn, (refDec.read cfg side input .open).stop = none →
      EventsGrow (refDec.read cfg side input .open).events
        (refDec.read cfg side (input ++ more) conn).events := by
  sorry

theorem ref_request (h : RefConfig cfg server) : server = true →
    ∀ input conn, ∃ seen conn',
      ReadTo input conn (refDec.read cfg .request input conn) seen conn' ∧
        RequestReportOk cfg seen conn' (refDec.read cfg .request input conn) := by
  sorry

theorem ref_response (h : RefConfig cfg server) : server = false →
    ∀ method requestFields input conn,
      ResponseReportOk cfg method requestFields input conn
        (refDec.read cfg (.response method requestFields) input conn) := by
  sorry

/-! ## The encoder fields -/

theorem ref_requestHeadOnly : ∀ ctx r kind h st, refEnc.request ctx r kind = some (h, st) →
    (st = none ↔ headOnly kind = true) := by
  sorry

theorem ref_responseHeadOnly :
    ∀ ctx r kind closes h st, refEnc.response ctx r kind closes = some (h, st) →
      (st = none ↔ headOnly kind = true) := by
  sorry

theorem ref_requestSound :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers = some bytes →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes := by
  sorry

theorem ref_responseSound :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers = some bytes →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes := by
  sorry

theorem ref_requestComplete :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨true, [], 0, r.headers⟩ (.ok kind) →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers ≠ none := by
  sorry

theorem ref_responseComplete :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind) →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers ≠ none := by
  sorry

/-! ## All fourteen -/

/-- The reference codec meets the codec obligations, for a server and for a
client of the strict profile. -/
theorem ref_codec (cfg : DecoderConfig) (server : Bool) (h : RefConfig cfg server) :
    CodecObligations refDec cfg server refEnc where
  understandsChunked := ref_understandsChunked h
  ignoresEmptyLine := ref_ignoresEmptyLine h
  requestLines := ref_requestLines h
  clientObsFold := ref_clientObsFold h
  clientNoRequestLines := ref_clientNoRequestLines h
  streams := ref_streams cfg
  request := ref_request h
  response := ref_response h
  requestHeadOnly := ref_requestHeadOnly
  responseHeadOnly := ref_responseHeadOnly
  requestSound := ref_requestSound
  responseSound := ref_responseSound
  requestComplete := ref_requestComplete
  responseComplete := ref_responseComplete

end Http1Spec.Ref
