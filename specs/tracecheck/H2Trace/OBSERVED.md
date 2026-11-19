# Observed HTTP/2 behavior beyond RFC 9113

Real HTTP/2 traffic, captured 2026-11-19 with curl 8.22.0 (nghttp2 1.70.0)
from AWS server 2 to 43 public sites and checked against the engine spec's
relation (`ClientConforms`, `engines/http2/verification/Http2EngineSpec/Framing.lean`).
Each entry gives the implementation, its behavior, the RFC sentence and the
captures. An entry with a relaxation is a named case of `Relaxation` in
`Observed.lean`: `ObservedConforms allowed` is `ClientConforms` with exactly
that send rule weakened, and `ObservedConforms []` is `ClientConforms`
(`observedConforms_nil`). The engine spec and the engine never import it.

## curl 8.22.0 / nghttp2 1.70.0 sends RST_STREAM on a closed stream

- Relaxation: `resetAfterClose`.
- Implementation: curl 8.22.0 built with nghttp2 1.70.0, as the client.
- Behavior: with `--max-filesize 1000` on a 78 to 88 KB file, curl decides
  to reset stream 1 at the first DATA chunk ("error 63 writing 1026 bytes of
  data, RST-ing stream" in its trace log), but the RST_STREAM leaves only
  after the server's DATA with END_STREAM has arrived. The request HEADERS
  carried END_STREAM, so stream 1 is closed by then.
- RFC: RFC 9113 section 5.1, closed: "An endpoint MUST NOT send frames other
  than PRIORITY on a closed stream." The spec states it in `stateAllowsSend`
  (`.closed .. => false`), applied by `sendViolations` as
  `SendRule.stateForbids`. Receivers must ignore such a RST_STREAM, so
  servers do not notice.
- Captures: `Traces/RealJquery03.lean` (code.jquery.com, step 16),
  `Traces/RealCdnjs04.lean` (cdnjs.cloudflare.com, step 22),
  `Traces/RealCrates03.lean` (static.crates.io, step 15). Each keeps its RFC
  rejection (`*_rejected`, `*_failure`); `ObservedVerdicts/` proves each
  accepted by `ObservedConforms [.resetAfterClose]` and rejected by
  `ObservedConforms []`.

## curl 8.22.0 / nghttp2 1.70.0 writes a library error into RST_STREAM's error code

- No relaxation: the spec accepts it.
- Behavior: the same RST_STREAM frames carry error code 0xfffffc7a,
  nghttp2's library error NGHTTP2_ERR_CALLBACK_FAILURE (-902) as a 32-bit
  value, where CANCEL (0x8) is meant. RealFacebook04 has the same code on a
  stream that is still open, and is accepted.
- RFC: RFC 9113 section 7: "Unknown or unsupported error codes MUST NOT
  trigger any special behavior. These MAY be treated by an implementation as
  being equivalent to INTERNAL_ERROR." Any 32-bit code is legal to send.
- Captures: RealJquery03, RealCdnjs04, RealCrates03, RealFacebook04.

## api.github.com closes with GOAWAY(COMPRESSION_ERROR) on a valid 16 KB field block

- No relaxation: the capture is accepted. A client accepts GOAWAY with any
  error code.
- Behavior: a request with 200 fields in one 16135-octet HEADERS frame. The
  checker proves the block decodes under RFC 7541 (`SendCompressionValid`).
  GitHub advertised no SETTINGS_MAX_HEADER_LIST_SIZE (only
  ENABLE_CONNECT_PROTOCOL=1, INITIAL_WINDOW_SIZE=67108864,
  MAX_CONCURRENT_STREAMS=100, MAX_FRAME_SIZE=68608) and answered
  GOAWAY(last_stream_id=1, COMPRESSION_ERROR) with no response. The other
  nine servers answered the same request with an HTTP status.
- RFC: RFC 9113 section 10.5.1: an oversized field block "can" get HTTP
  status 431; COMPRESSION_ERROR (sections 4.3 and 7) is for a field block
  that fails to decompress, which this one does not.
- Capture: `Traces/RealApigithubbig01.lean`.
