import Http1Reference.Server

/-!
# The server decoder's reports are the ones the spec allows

The statements the decoder fields of `CodecObligations` rest on, for the verdict
functions of `Server.lean`.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-! ## The reports are the ones the spec allows -/

/-- What the server decoder needs of its configuration: the strict profile, and
that chunked is understood. Limits and `maxContent` are free. -/
structure ServerConfig (cfg : DecoderConfig) : Prop where
  strict : StrictServer cfg.choices
  chunked : ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true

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
  sorry

/-- The report at the end of the stream is right. -/
theorem requestEnd_ok (cfg : DecoderConfig) (h : ServerConfig cfg) (p : Bytes) (conn : ConnEnd)
    (hc : conn ≠ .open) (hw : (requestOpen cfg p).stop = none) :
    RequestReportOk cfg p conn (requestEnd cfg p) := by
  sorry

/-- A request that ended stays the same request when more octets follow: they
are what comes after it. -/
theorem requestOpen_next_append (cfg : DecoderConfig) (p more rest : Bytes)
    (h : (requestOpen cfg p).stop = some (.next rest)) :
    requestOpen cfg (p ++ more) = ⟨(requestOpen cfg p).events, some (.next (rest ++ more))⟩ := by
  sorry

/-- Reading more octets of an unfinished request only adds events; content may
be cut differently. -/
theorem requestOpen_grows (cfg : DecoderConfig) (p more : Bytes)
    (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestOpen cfg (p ++ more)).events := by
  sorry

theorem requestEnd_grows (cfg : DecoderConfig) (p : Bytes) (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestEnd cfg p).events := by
  sorry

end Http1Spec.Ref
