import Http3Trace.Traces.Local

namespace Http3Trace.Negative
open QuicTrace.Traces.Local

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

end Http3Trace.Negative
