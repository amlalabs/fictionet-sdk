import Quic.Facts.PacketRules
import Quic.Spec.Streams

section

namespace QuicSpec.Streams
open QuicSpec
/- RFC 9000 §3.3, verbatim:

   A sender MUST NOT send any of these frames from a terminal state
   ("Data Recvd" or "Reset Recvd").  A sender MUST NOT send a STREAM or
   STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
   any terminal state -- that is, after sending a RESET_STREAM frame.  A
   receiver could receive any of these three frames in any state, due to
   the possibility of delayed delivery of packets carrying them.
-/
/-- RFC 9000 3.3: "A sender MUST NOT send any of these frames from a terminal
state ("Data Recvd" or "Reset Recvd"). A sender MUST NOT send a STREAM or
STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or any
terminal state -- that is, after sending a RESET_STREAM frame." -/
theorem terminal_sends_nothing {s t : SendStreamPhase} {e : SendEvent} (h : SendStep s e t) :
    ¬ SendTerminal s := by
  cases h <;> simp [SendTerminal]

/- RFC 9000 §3.3, verbatim:

   A sender MUST NOT send any of these frames from a terminal state
   ("Data Recvd" or "Reset Recvd").  A sender MUST NOT send a STREAM or
   STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
   any terminal state -- that is, after sending a RESET_STREAM frame.  A
   receiver could receive any of these three frames in any state, due to
   the possibility of delayed delivery of packets carrying them.
-/
theorem reset_sent_sends_no_data {t : SendStreamPhase} {fin : Bool}
    (h : SendStep .resetSent (.sendFrame fin) t) : False := by
  cases h

end QuicSpec.Streams

end
