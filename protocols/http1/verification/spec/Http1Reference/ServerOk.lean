import Http1Reference.ServerOk5

/-!
# The server decoder's reports are the ones the spec allows

The statements the decoder fields of `CodecObligations` rest on, for the verdict
functions of `Server.lean`. The proofs are in the helper files, one per step:
`ServerOk1` (the shape of `requestOpen`, and how reports grow), `ServerOk2`
(which errors apply to a head), `ServerOk3` and `ServerOk3b` (the rejected
head), `ServerOk4` and `ServerOk4b` (the delivered head and its body),
`ServerOk5` (the unfinished head, and the end of the stream).
-/

namespace Http1Spec.Ref

open Interface ServerOkFacts

set_option autoImplicit false

/-! ## The reports are the ones the spec allows -/

/-- What the server decoder needs of its configuration: the strict profile, and
that chunked is understood. Limits and `maxContent` are free. -/
structure ServerConfig (cfg : DecoderConfig) : Prop where
  strict : StrictServer cfg.choices
  chunked : ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true
  /-- RFC 9112 3: a server supports request-lines of 8000 octets, so the limit on the request-target is not zero. -/
  target : 0 < cfg.limits.maxTarget

/-- Each report is right. One that waits: for its octets, while the connection is
open. One that ends the request: for its octets, however the stream then ends.
One that stops and closes: for the octets read when it stopped (`seen`, which
are all of `p` except when a body error was known before the last of them),
however the stream then ends; and it is the report on those octets. -/
theorem requestOpen_ok (cfg : DecoderConfig) (h : ServerConfig cfg) (p : Bytes) :
    match (requestOpen cfg p).stop with
    | none => RequestReportOk cfg p .open (requestOpen cfg p)
    | some .close => ∃ seen, seen <+: p ∧ requestOpen cfg seen = requestOpen cfg p ∧
        ∀ conn, RequestReportOk cfg seen conn (requestOpen cfg p)
    | some _ => ∀ conn, RequestReportOk cfg p conn (requestOpen cfg p) := by
  have hS := h.strict
  have hpos := h.target
  by_cases hc : ∃ start fls ah, headOf cfg.choices true p = .complete start fls ah
  · obtain ⟨start, fls, ah, hc⟩ := hc
    cases hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls with
    | error e =>
      obtain ⟨hp, hseen⟩ := rejected_complete_report hS hpos hc hj
      rw [hp] at hseen ⊢
      exact hseen
    | ok v =>
      obtain ⟨rl, fs, kind⟩ := v
      exact delivered_report hS hpos hc hj
  · have hu : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah :=
      fun a b c hh => hc ⟨a, b, c, hh⟩
    rcases requestOpen_unfinished_cases cfg p hu with hw | ⟨e, hr⟩
    · have := wait_unfinished hS hu hw
      rw [hw]
      exact this
    · have := fun conn => rejected_unfinished_report hS hpos hu hr conn
      rw [hr] at this ⊢
      exact ⟨p, List.prefix_refl p, hr, this⟩

/-- The report at the end of the stream is right. -/
theorem requestEnd_ok (cfg : DecoderConfig) (h : ServerConfig cfg) (p : Bytes) (conn : ConnEnd)
    (hc : conn ≠ .open) (hw : (requestOpen cfg p).stop = none) :
    RequestReportOk cfg p conn (requestEnd cfg p) := by
  have hS := h.strict
  have hpos := h.target
  by_cases hcomp : ∃ start fls ah, headOf cfg.choices true p = .complete start fls ah
  · obtain ⟨start, fls, ah, hcomp⟩ := hcomp
    cases hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls with
    | error e =>
      rw [(rejected_complete_report hS hpos hcomp hj).1] at hw
      simp [rejected] at hw
    | ok v =>
      obtain ⟨rl, fs, kind⟩ := v
      exact end_delivered hS hpos hcomp hj hw conn hc
  · have hu : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah :=
      fun a b c hh => hcomp ⟨a, b, c, hh⟩
    exact end_unfinished hS hpos hu (requestOpen_unfinished_wait cfg p hu hw) conn hc

/-- A request that ended stays the same request when more octets follow: they
are what comes after it. -/
theorem requestOpen_next_append (cfg : DecoderConfig) (p more rest : Bytes)
    (h : (requestOpen cfg p).stop = some (.next rest)) :
    requestOpen cfg (p ++ more) = ⟨(requestOpen cfg p).events, some (.next (rest ++ more))⟩ :=
  requestOpen_next_append' cfg p more rest h

/-- Reading more octets of an unfinished request only adds events; content may
be cut differently. -/
theorem requestOpen_grows (cfg : DecoderConfig) (p more : Bytes)
    (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestOpen cfg (p ++ more)).events :=
  requestOpen_grows' cfg p more h

theorem requestEnd_grows (cfg : DecoderConfig) (p : Bytes) (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestEnd cfg p).events :=
  requestEnd_grows' cfg p h

end Http1Spec.Ref
