import Http3Trace.Traces.Local

namespace Http3Trace.Negative
open QuicTrace.Traces.Local Http3Spec

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Change one byte of the server's first STREAM slice without moving a
QUIC frame boundary or changing a STREAM length. -/
def changeServerStream (id index : Nat) (value : UInt8) : List QuicTrace.PacketView :=
  aioquic.map fun p =>
    if p.fromServer then
      let frames := p.frames.map fun view =>
        match view.frame with
        | .stream stream 0 bytes fin =>
          if stream = id then
            { view with
              frame := .stream stream 0 (bytes.set index value) fin
              tail := view.tail.set index value }
          else view
        | _ => view
      { p with frames := frames, payload := frames.flatMap (·.bytes) }
    else p

def dataOnControl := changeServerStream 3 1 0
def dataBeforeHeaders := changeServerStream 0 0 0

theorem data_on_control : ¬ Conforms dataOnControl := by decide +kernel
theorem data_on_control_clause : failures dataOnControl = [.streamFrames true 3] := by decide +kernel

theorem data_before_headers : ¬ Conforms dataBeforeHeaders := by decide +kernel
theorem data_before_headers_clause : failures dataBeforeHeaders = [.streamFrames true 0] := by
  decide +kernel

/-! The message frame sequence of RFC 9114 §4.1, frame by frame. -/

def hdrs : Frame := .headers [0, 0]
def body : Frame := .data [1]
def grease : Frame := .unknown 0x21 []

/-- Header section, content, trailer section, with an unknown frame between. -/
theorem response_with_trailers :
    MessageFramesOk .response [hdrs, body, grease, body, hdrs] := by decide
/-- Interim responses before the final one, then content. -/
theorem response_after_interim :
    MessageFramesOk .response [hdrs, hdrs, body, hdrs] := by decide
theorem request_with_trailers : MessageFramesOk .request [hdrs, body, hdrs] := by decide
theorem request_trailers_only : MessageFramesOk .request [hdrs, hdrs] := by decide

/-- "a DATA frame before any HEADERS frame ... is considered invalid". -/
theorem response_data_first : ¬ MessageFramesOk .response [body, hdrs] := by decide
theorem request_data_first : ¬ MessageFramesOk .request [grease, body, hdrs] := by decide
/-- "a HEADERS or DATA frame after the trailing HEADERS frame". -/
theorem response_data_after_trailers :
    ¬ MessageFramesOk .response [hdrs, body, hdrs, body] := by decide
theorem request_data_after_trailers : ¬ MessageFramesOk .request [hdrs, hdrs, body] := by decide
theorem response_two_trailers : ¬ MessageFramesOk .response [hdrs, body, hdrs, hdrs] := by decide
theorem request_two_trailers : ¬ MessageFramesOk .request [hdrs, body, hdrs, hdrs] := by decide
/-- Interim responses are responses only (§4.1). -/
theorem request_second_header_section : ¬ MessageFramesOk .request [hdrs, hdrs, hdrs] := by decide
theorem request_empty : ¬ MessageFramesOk .request [] := by decide
theorem response_empty : ¬ MessageFramesOk .response [grease] := by decide

end Http3Trace.Negative
