import Http1Engine.Lemmas.Runs.HeadReport
import Http1DecoderRespRead

/-! # The client's head report: what a response head says about closing

`response_head` (`rules.rs`) decides from the decoder's head whether the
client stops sending requests after a response and whether it closes after it:
`after` (the decoder's `After`, what follows the response), `connection_close`
(the option "close") and `faulty` (Transfer-Encoding in an HTTP/1.0 message).
The `connection::Rules` client methods take that decision as a hypothesis
(`interim_received_spec`'s `hstops`, `final_received_spec`'s `hcloses`): a
response after which the connection does not persist (`responseEnds`, RFC 9112
6.1, 6.3, 9.3, 9.6) makes the decision true.

Here that decision is read from the octets: the decoder's head satisfies the
codec's account of a delivered response head (`Http1Rfc.ResponseHeadReads`,
over the octets the decoder's spans index), and from it
* `interim_stops`: for an interim response (framed with no body), `responseEnds`
  for its version and fields makes `close | ends | faulty` true;
* `final_closes`: for a final response whose body is not a tunnel or a switch,
  `responseEnds` with `toClose` of its framing makes `ends | close | faulty`
  true. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1Spec.Ref

namespace Http1EngineRuns

set_option autoImplicit false

/-- The engine's `faulty` (Transfer-Encoding in an HTTP/1.0 message) is true
for a head the decoder read whose version and fields `framingForbidsReuse`
for a response (RFC 9112 6.1). -/
theorem faulty_of_reuse {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.ResponseHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.ResponseHeadReads ch bytes read rows sl fs kind)
    (h : framingForbidsReuse false sl.version fs) :
    read.transfer_encoding = true ∧ read.version.minor.val = 0 := by
  rcases h with ⟨h, -⟩ | ⟨hv, hte⟩
  · cases h
  · refine ⟨hR.transfer_encoding.mpr hte, ?_⟩
    have := hR.version
    rw [hv] at this
    unfold Http1Bridge.Head.specVersion at this
    simp only [http10, Version.mk.injEq] at this
    exact this.2

/-- After a response whose connection does not persist, the decoder's `after`
is `Close`, for a body that is not a tunnel or a switch. -/
theorem after_close_of_not_persists {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.ResponseHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.ResponseHeadReads ch bytes read rows sl fs kind)
    (htn : kind ≠ .tunnel) (hsw : kind ≠ .switched)
    (h : ¬ persists ch sl.version fs) : read.after = .Close := by
  have ha := hR.after []
  rw [ha]
  unfold responseAfter Http1Rfc.respOf
  simp only
  have hp : persistsB ch sl.version fs = false := by
    cases hb : persistsB ch sl.version fs
    · rfl
    · exact absurd ((persistsB_iff _ _ _).mp hb) h
  split
  · rfl
  · cases kind <;> simp_all [toClose, Http1Bridge.Head.afterShape]

/-- After a response whose body runs to the close, the decoder's `after` is
`Close`. -/
theorem after_close_of_toClose {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.ResponseHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.ResponseHeadReads ch bytes read rows sl fs kind)
    (ht : toClose kind = true) : read.after = .Close := by
  have ha := hR.after []
  rw [ha]
  unfold responseAfter
  simp only [ht, ↓reduceIte]
  split
  · rfl
  · cases kind <;> simp_all [toClose, Http1Bridge.Head.afterShape]

/-- Reasons a decoded response head requires the client to close or stop requests. -/
inductive ClientStopReason (read : fictionet_proto_http1.http1.head.ResponseHead) : Prop where
  | afterClose (h : read.after = .Close)
  | connClose (h : read.connection_close = true)
  | faulty (hte : read.transfer_encoding = true) (h10 : read.version.minor.val = 0)

/-- An interim response (framed with no body) after which the connection does
not persist makes `client_interim`'s decision to stop requests true:
`close | ends | faulty`, with `ends` the decoder's `after` being `Close`. -/
theorem interim_stops {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.ResponseHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.ResponseHeadReads ch bytes read rows sl fs kind)
    (hk : kind = .none) (h : responseEnds ch sl.version fs false) :
    ClientStopReason read := by
  rcases h with h | h | h
  · cases h
  · exact .afterClose (after_close_of_not_persists hR (by rw [hk]; simp) (by rw [hk]; simp) h)
  · have hf := faulty_of_reuse hR h
    exact .faulty hf.1 hf.2

/-- A final response, framed as neither a tunnel nor a switch, after which the
connection does not persist (with `toClose` of its framing) makes
`response_head`'s `closes` true: the decoder's `after` is `Close`, or the head
has "close", or it is faulty. -/
theorem final_closes {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.ResponseHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.ResponseHeadReads ch bytes read rows sl fs kind)
    (htn : kind ≠ .tunnel) (hsw : kind ≠ .switched)
    (h : responseEnds ch sl.version fs (toClose kind)) :
    ClientStopReason read := by
  rcases h with h | h | h
  · exact .afterClose (after_close_of_toClose hR h)
  · exact .afterClose (after_close_of_not_persists hR htn hsw h)
  · have hf := faulty_of_reuse hR h
    exact .faulty hf.1 hf.2

end Http1EngineRuns

#print axioms Http1EngineRuns.interim_stops
#print axioms Http1EngineRuns.final_closes
