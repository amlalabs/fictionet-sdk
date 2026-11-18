import QuicTrace.Traces.Local

namespace QuicTrace.Negative
open QuicTrace.Traces.Local

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def nonzeroReserved : List PacketView :=
  aioquic.modify 0 fun p => { p with header := p.header.set 0 (p.header.getD 0 0 ||| 4) }

theorem nonzero_reserved : ¬ Conforms nonzeroReserved := by decide +kernel
theorem nonzero_reserved_clause : failures nonzeroReserved = [.header 0] := by decide +kernel

def initialStream : List PacketView :=
  aioquic.modify 0 fun p =>
    let stream : FrameView := ⟨.stream 0 0 [0x61] false, 10, [10], [[0], [1]], [0x61]⟩
    { p with frames := p.frames ++ [stream], payload := p.payload ++ stream.bytes }

theorem initial_stream : ¬ Conforms initialStream := by decide +kernel
theorem initial_stream_clause : failures initialStream = [.frameRule 0 1] := by decide +kernel

end QuicTrace.Negative
