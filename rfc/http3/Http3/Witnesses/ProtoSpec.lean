import Http3.Facts.Message
import Http3.Facts.Progress
import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures
import Qpack.Witnesses.Fixtures
import WirePrelude
import WireVarint

section

namespace Http3Spec
/-- The sample decodings of RFC 9000 Appendix A.1. -/
example : decodeVarint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] =
    some (151288809941952652, []) := by decide
example : decodeVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) := by decide
example : decodeVarint [0x7b, 0xbd] = some (15293, []) := by decide
example : decodeVarint [0x25] = some (37, []) := by decide
example : decodeVarint [0x40, 0x25] = some (37, []) := by decide

example : isGrease 0x21 = true ∧ isGrease 0x40 = true ∧ isGrease 0x3ffffffffffffffe = true ∧
    isGrease 0x22 = false := by decide

namespace FrameType
end FrameType
namespace StreamType
end StreamType
namespace SettingId
end SettingId
/-- RFC 9114 section 4.3.1: field validation does not guess the original target.
The same fields may convey an existing authority, but cannot accompany a target
which has none. The target proposition comes from shared semantics. -/
example :
    let fs := [(lit ":method", lit "GET"), (lit ":scheme", lit "example"),
      (lit ":path", lit "/"), (lit "host", lit "example.test")]
    (requestHeaderCheck fs).must = false ∧ (requestHeaderCheck fs).may = false ∧
    HttpSemantics.TargetAuthorityOmitted .http3
      (some (HttpSemantics.ascii "example.test")) (semanticsFields fs) ∧
    ¬HttpSemantics.TargetAuthorityOmitted .http3 none (semanticsFields fs) := by
  unfold HttpSemantics.TargetAuthorityOmitted
  decide +kernel

/-- RFC 9114 section 4.3.1: extension policy is explicit, while http and https
always require authority. Repeated :authority remains a permitted rejection. -/
example :
    let fs := [(lit ":method", lit "GET"), (lit ":scheme", lit "example"),
      (lit ":path", lit "/")]
    (requestHeaderCheck fs).must = false ∧
    (requestHeaderCheckWith (fun _ => false) (fun s => s == lit "example") fs).must = true ∧
    (requestHeaderCheck [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
      (lit ":path", lit "/")]).must = true := by decide +kernel

/-- RFC 9114 section 4.4 and RFC 9110 section 9.3.6: CONNECT uses a TCP port,
not an arbitrary decimal URI port. HTTP/3 retains path-absolute, not HTTP/2's
absolute-path (RFC 9114 section 4.3.1). -/
example : isAuthorityForm (lit "example.test:443") = true ∧
    isAuthorityForm (lit "example.test:65536") = false ∧
    isAuthorityForm (lit "example.test:") = false ∧
    isAuthorityForm (lit "user@example.test:443") = false ∧
    validPath true (lit "GET") (lit "/a?b") = true ∧
    validPath true (lit "GET") (lit "//a") = false := by decide +kernel

/-- RFC 9114 section 4.2 and RFC 9110 sections 5.6.1 and 10.1.4:
received TE uses the list grammar, and no coding other than trailers passes. -/
example : teBad true (lit "te", lit "trailers, , TRAILERS") = false ∧
    teBad true (lit "te", lit "trailers, gzip") = true ∧
    teBad false (lit "te", lit "trailers") = true := by decide +kernel

/-- RFC 9110 section 8.6: HTTP/3's repeated-decimal recovery does not permit
empty members. No HTTP/1-specific recovery is imported into this version. -/
example : contentLengthOf [(lit "content-length", lit "5, 5")] = .repeated 5 ∧
    contentLengthOf [(lit "content-length", lit "5,,5")] = .invalid := by decide +kernel

example : badFieldLines [(lit "X-Test", lit "value")] = true ∧
    badFieldLines [(lit "x-test", [0x0d])] = true ∧
    fieldValue (lit "x-test", lit "  value\t") = lit "value" := by decide +kernel

/-! ### Checks -/

/-- An empty SETTINGS frame, type 0x04 and length 0 (§7.2.4), splits off
whole and decodes with no error; the GOAWAY after it waits for its last
octet. -/
example : (splitFrame [0x04, 0x00, 0x07, 0x01]).map (fun p => (checkPayload p.1, p.2)) =
    some ({ frame := some (.settings []) }, [0x07, 0x01]) := by decide
example : splitFrame [0x07, 0x01] = none := by decide

/-- A GOAWAY whose payload has an extra octet after the stream ID is a
connection error of type H3_FRAME_ERROR (§7.1, §7.2.6). -/
example : (splitFrame [0x07, 0x02, 0x00, 0x00]).map (fun p => checkPayload p.1) =
    some { frame := none, must := [.conn .frameError] } := by decide

/-- A push stream header, type 0x01 then push ID 0 (§6.2.2), read as two
variable-length integers. -/
example : (decodeVarint [0x01, 0x00]).bind (fun p => decodeVarint p.2) = some (0, []) := by decide

end Http3Spec

end

section

namespace Http3Spec
/-- Instances of RFC 9114 Figures 3 and 7: an empty SETTINGS frame and a
SETTINGS frame advertising a field-section limit of 64. Unlike QUIC frame
types, the HTTP/3 type may use a nonminimal varint (RFC 9000 Section 16). -/
example : splitFrame [0x04, 0x00] = some (⟨0x04, []⟩, []) ∧
    splitFrame [0x40, 0x04, 0x03, 0x06, 0x40, 0x40] =
      some (⟨0x04, [0x06, 0x40, 0x40]⟩, []) ∧
    (checkPayload ⟨0x04, [0x06, 0x40, 0x40]⟩).frame =
      some (.settings [⟨0x06, 64⟩]) := by decide

/-- RFC 9114 Sections 7.1 and 6.2.1: a truncated frame waits while the stream
is open. Clean control-stream closure requires both the truncation error and
the independently required critical-stream error. -/
example : splitFrame [0x04, 0x02, 0x06] = none ∧
    (step { role := .client } (.control false) (.finish [0x04, 0x02, 0x06])).must =
      [.conn .closedCriticalStream, .conn .frameError] := by decide

/-- A SETTINGS frame with a reserved HTTP/2 identifier (0x02 = ENABLE_PUSH, value 1)
requires H3_SETTINGS_ERROR (§7.2.4.1, Appendix A.3). -/
example : (checkPayload ⟨0x04, [0x02, 0x01]⟩).must = [.conn .settingsError] := by decide +kernel

/-- A SETTINGS payload that ends inside a parameter requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x04, [0x06]⟩).must = [.conn .frameError] := by decide +kernel

/-- A GOAWAY payload with a byte after the integer requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x07, [0x00, 0x00]⟩).must = [.conn .frameError] := by decide +kernel

/-- A reserved frame type (0x21) decodes as an unknown frame with no error (§7.2.8). -/
example : checkPayload ⟨0x21, [0xff]⟩ = { frame := some (.unknown 0x21 [0xff]) } := by decide +kernel

/-- Unknown and reserved error codes mean H3_NO_ERROR (§8). -/
example : interpretErrorCode 0x21 = .noError ∧ interpretErrorCode 0x0108 = .idError := by decide +kernel

/-- H3_MESSAGE_ERROR in a connection close keeps its meaning (§8, §4.1.2). -/
example : codeMeanings .client .connClose false 0x010e = [.messageError] := by decide +kernel

/-- The peer's STOP_SENDING on this endpoint's control stream requires
H3_CLOSED_CRITICAL_STREAM (§6.2.1). -/
example : (step { role := .server } (.own .control) (.stopSending 0x0100)).must =
    [.conn .closedCriticalStream] := by decide +kernel

/-- A reused push ID in a push stream header requires H3_ID_ERROR (§6.2.2). -/
example : (step { role := .client, maxPushId := some 5, pushStreamIds := [3] } .awaitingPushId
    (.pushId 3)).must = [.conn .idError] := by decide +kernel

/-- A well-formed GET request header section is not malformed (§4.3.1). -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/a?b")] = {} := by decide +kernel

/-- An uppercase field name makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/"),
     (lit "Accept", lit "*/*")]).must = true := by decide +kernel

/-- A CONNECT request with :path, or without a port, is malformed (§4.4). -/
example : (requestHeaderCheck
    [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443"),
     (lit ":path", lit "/")]).must = true ∧
    (requestHeaderCheck [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com")]).must
      = true ∧
    (requestHeaderCheck
      [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443")]) = {} := by
  decide +kernel

/-- A response without :status, or with 101, is malformed (§4.3.2, §4.5). -/
example : (responseHeaderCheck [(lit "server", lit "x")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "101")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "200")]).must = false := by decide +kernel

/-- TE other than "trailers" makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"), (lit "te", lit "gzip")]).must = true := by
  decide +kernel

/-- IPv6 literals (RFC 3986 §3.2.2). -/
example : isHost (lit "[::1]") = true ∧ isHost (lit "[2001:db8::7]") = true ∧
    isHost (lit "[1:2:3:4:5:6:7:8:9]") = false ∧ isHost (lit "[::ffff:192.0.2.1]") = true := by
  decide +kernel

/-- SP and HTAB around a field value are not invalid characters (§10.3, RFC 9110 §5.5),
and the evaluated value excludes them: " trailers " is TE "trailers". -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", lit " */*\t"), (lit "te", lit " trailers ")] = {} := by decide +kernel

/-- A NUL in a field value is an invalid character (§10.3). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", [0x61, 0x00])]).must = true := by decide +kernel

/-- A push stream whose promise carried a POST, or a GET with a non-zero Content-Length,
must not be used (§4.6); one for a GET with no content may be. -/
example :
    (step { role := .client, promised := [(1, [(lit ":method", lit "POST")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client,
            promised := [(1, [(lit ":method", lit "GET"), (lit "content-length", lit "4")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client, promised := [(1, [(lit ":method", lit "GET")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = false := by
  decide +kernel

/-- A single unknown setting zero is ignored; duplicate zero identifiers retain
the separately permitted duplicate error (§7.2.4, §7.2.4.1). -/
example : (checkPayload ⟨0x04, [0x00, 0x01]⟩).must = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01]⟩).may = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01, 0x00, 0x02]⟩).may = [.conn .settingsError] := by
  decide +kernel

/-- Request error codes on unrelated streams have no request meaning (§8), while
generic internal errors can refer to a stream (§8.1). -/
example : codeMeanings .client (.resetStream .other) false 0x010d = [.noError] ∧
    codeMeanings .client (.resetStream .push) false 0x010b = [.noError] ∧
    codeMeanings .client (.resetStream .other) false 0x0102 = [.internalError] := by
  decide +kernel

/-- Connection promotion does not permit claiming a processed request was rejected
without processing (§4.1.1, §8). -/
example : ¬ CanSendCode .server .connClose true false .requestRejected := by
  unfold CanSendCode
  decide

/-- An unknown-frame constructor cannot encode the SETTINGS type (§7.1, §7.2.4). -/
example : ¬ PayloadEncoding (.unknown 0x04 []) [] := by
  unfold PayloadEncoding
  decide

/-- Safe unknown stream types need not be grease types (§6.2). -/
example : EncodesUniHeader (.unknown 0x10) [0x10] ∧
    CanOpenUnknownStream 0x10 false false := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    exact ⟨0, by decide, by decide, by decide⟩
  · unfold CanOpenUnknownStream
    decide

/-- The first final response settles CONNECT success; a later status cannot replace
it, and interim responses may precede success (§4.1, §4.4). -/
example : receivedConnectComplete
    [[(lit ":status", lit "404")], [(lit ":status", lit "200")]] = false ∧
    receivedConnectComplete
    [[(lit ":status", lit "103")], [(lit ":status", lit "200")]] = true := by
  decide +kernel

/-- A client cannot send a pushed response, even if the message framing itself is
valid (§6.2.2). -/
example : ¬ CanSendMessageFrame { role := .client } .push {} (.headers [])
    [(lit ":status", lit "200")] := by
  simp [CanSendMessageFrame]

/-- A GET promise arriving after a pushed response has cleanly ended completes the
mandatory Content-Length check on that push (§4.6, §4.1.2). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [(0, .messageError)] := by
  decide +kernel

/-- A late HEAD promise does not impose a content-length equality on its response
(§4.6, §4.1.2; RFC 9110 §6.4.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "HEAD"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [] ∧ p.pushMay = [] := by
  decide +kernel

/-- Invalid Content-Length syntax is retained for a late promise; resetting the
push discards pending acceptance rather than demanding a later clean-end check
(§4.6, §4.1.2, §7.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "bad")])
    let fields := [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
                   (lit ":authority", lit "example.com"), (lit ":path", lit "/")]
    let p := step h.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    let r := step h.next.1 h.next.2 (.reset 0x010c)
    let afterReset := step r.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    p.pushMust = [(0, .messageError)] ∧ afterReset.pushMust = [] := by
  decide +kernel

/-- Simultaneous malformed-message errors can reset the request and affected push
without closing the connection (§8). -/
example : Allowed
    { must := [msgErr], pushMust := [(0, .messageError)],
      next := ({ role := .client }, .response {}) }
    (.streamErrors (some .messageError) [(0, .messageError)]) := by
  simp [Allowed, msgErr, Err.isConn]

namespace Examples
example : SendTransitions fresh startupRun started := by
  apply SendTransitions.cons (mid := opened)
  · exact ⟨rfl, rfl⟩
  · apply SendTransitions.cons
    · refine ⟨rfl, ?_, rfl⟩
      have encoding : ∃ bytes, EncodesFrame (.settings []) bytes := by
        refine ⟨[4, 0], [4], [0], [], ?_, SettingsEncoding.nil, ?_, rfl⟩
        · exact ⟨0, rfl, by decide, by decide⟩
        · exact ⟨0, rfl, by decide, by decide⟩
      simpa [CanSendControlFrame, SendableFrame, opened, fresh, Frame.type,
        FrameType.settings, FrameType.data, FrameType.headers, FrameType.pushPromise,
        hasDup, SettingsValues.ofParams, lookupSetting] using encoding
    · exact SendTransitions.nil _

/-- §7.2.4.2: a server that now advertises no SETTINGS_MAX_FIELD_SECTION_SIZE cannot
accept 0-RTT from a client that remembers one. Every SETTINGS frame carrying its
current settings omits the remembered setting. -/
example : ¬ CanAcceptZeroRtt { role := .server } (some [⟨0x06, 100⟩]) := by
  rintro ⟨_, _, ps, same, violation, _⟩
  have omitted : lookupSetting ps SettingId.maxFieldSectionSize = none :=
    congrArg SettingsValues.maxFieldSectionSize same
  unfold zeroRttSettingsViolation at violation
  rw [omitted] at violation
  simp [lookupSetting, SettingId.maxFieldSectionSize] at violation

/-- §7.2.4.2: the same client is accepted by a server that advertises a limit at least
as large, and by one that kept the remembered QPACK limits or raised the blocked
streams. -/
example : CanAcceptZeroRtt
    { role := .server, settings := { maxFieldSectionSize := some 200 } }
    (some [⟨0x06, 100⟩]) := by
  refine ⟨rfl, by decide, [⟨0x06, 200⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩
  decide

example : CanAcceptZeroRtt
    { role := .server, settings := { qpackMaxTableCapacity := 64, qpackBlockedStreams := 8 } }
    (some [⟨0x01, 64⟩, ⟨0x07, 4⟩]) := by
  refine ⟨rfl, by decide, [⟨0x01, 64⟩, ⟨0x07, 8⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩

end Examples
end Http3Spec

end

section

namespace Http3Spec.Message
open HttpSemantics
namespace Examples
example : ¬ MessageTail [.trailers [], .data [Wire.byte 1]] [Wire.byte 1] [] := by
  intro impossible
  cases impossible

end Examples
end Http3Spec.Message

end

section

set_option autoImplicit false
namespace Http3Spec.Properties.Progress
open Http3Spec
example : InitialSendState zeroRttServer ∧
    Representable ({ maxFieldSectionSize := some 200 } : SettingsValues) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => (by cases h), ?_⟩,
    fun n h => (by cases h; decide), by decide, by decide⟩
  intro rem h
  cases h
  refine ⟨rfl, by decide, [⟨0x06, 200⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩
  decide

end Http3Spec.Properties.Progress

end
