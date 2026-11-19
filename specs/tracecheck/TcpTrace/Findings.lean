import TcpTrace.Traces.Internet.Abort

namespace TcpTrace.Findings
open TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Linux 7.0.0-1017-aws aborts a connection (SO_LINGER 0, from CLOSE-WAIT)
with `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=RST,ACK>`. RFC 9293 §3.10.5 sends
`<SEQ=SND.NXT><CTL=RST>`, which `SendRules` states as `f.ack = false` for a
reset that is not an owed reply. The reset is at SND.NXT and in a state where
ABORT sends one; the ACK bit is the only departure. -/
theorem abortDebianOrg_reset_with_ack : failures abortDebianOrg = [(8, .reset)] := by
  decide +kernel

end TcpTrace.Findings
