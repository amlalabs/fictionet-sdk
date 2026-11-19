import QuicTrace.Traces.Net.GoogleWwwVn
import QuicTrace.Traces.Net.AioquicRetryBasic

/-! Counterfactual edits of network captures that the checks must reject: one
changed field each, so each theorem shows one rule has force. -/

namespace QuicTrace.NetNegative
open QuicTrace.Traces.Net QuicSpec

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- RFC 9000 19.7: "Clients MUST NOT send NEW_TOKEN frames". Packet 22 of
`GoogleWwwVn.trace` is a client 1-RTT packet with one ACK frame. -/
def clientNewToken : List PacketView :=
  GoogleWwwVn.trace.modify 22 fun p =>
    let token : FrameView := ⟨.newToken [0x61], 7, [7], [[1]], [0x61]⟩
    { p with frames := p.frames ++ [token], payload := p.payload ++ token.bytes }

theorem client_new_token : ¬ Conforms clientNewToken := by decide +kernel
theorem client_new_token_clause : failures clientNewToken = [.frameRule 22 1] := by decide +kernel

/-- RFC 9000 6.2: a Version Negotiation packet that lists the version the
client offered (wire bytes extended to match). -/
def vnListsProbe : VnView :=
  { GoogleWwwVn.vn with
    versions := GoogleWwwVn.vn.versions ++ [longVersion GoogleWwwVn.vn.probe]
    wire := GoogleWwwVn.vn.wire ++ beBytes 4 (longVersion GoogleWwwVn.vn.probe) }

theorem vn_lists_probe : ¬ VnOk vnListsProbe := by decide +kernel

/-- RFC 9000 17.2.5.2: the client Initial after a Retry must carry the
Retry's token and use its Source Connection ID; the first Initial does not. -/
def retryNextIsFirst : RetryView :=
  { AioquicRetryBasic.retry with next := AioquicRetryBasic.retry.first, nextTokenLen := [0] }

theorem retry_next_is_first : ¬ RetryOk retryNextIsFirst := by decide +kernel

end QuicTrace.NetNegative
