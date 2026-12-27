import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckOpen

/-! # Reached sequence positions sit below the receive shift guard

The native header-predicted receive path (crates/layers/tcp/src/lib.rs
`take_predicted`) runs only when `(recv.next >> 61) == 0`. Every sequence
position the loopback handshake reaches is `CYCLE + ISS + 1` for a 32-bit
ISS, so it is at most `2^33`, far below `2^61`. These lemmas give that bound
for both directions of the final-ACK predecessor. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The client's next sequence position after the handshake is at most
`2^33`. -/
theorem loopback_final_ack_client_next_le {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort) :
    pre.cliNext64.val ≤ 2 ^ 33 := by
  have iss := pre.cliIss32.hBounds
  have cycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  rw [pre.cliNextVal, pre.cliIssVal, cycle]
  change pre.cliIss32.val < 2 ^ 32 at iss
  omega

/-- The server's next sequence position after the handshake is at most
`2^33`. -/
theorem loopback_final_ack_server_next_le {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort) :
    pre.srvNext64.val ≤ 2 ^ 33 := by
  have iss := pre.srvIss32.hBounds
  have cycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  rw [pre.srvNextVal, pre.srvIssVal, cycle]
  change pre.srvIss32.val < 2 ^ 32 at iss
  omega

/-- The server row's RCV.NXT (the client's next position) passes the native
receive shift guard. -/
theorem loopback_final_ack_client_next_below_shift {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort) :
    pre.cliNext64.val < 2 ^ 61 := by
  have le := loopback_final_ack_client_next_le pre
  omega

/-- The client row's RCV.NXT (the server's next position) passes the native
receive shift guard. -/
theorem loopback_final_ack_server_next_below_shift {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort) :
    pre.srvNext64.val < 2 ^ 61 := by
  have le := loopback_final_ack_server_next_le pre
  omega

#print axioms loopback_final_ack_client_next_below_shift
#print axioms loopback_final_ack_server_next_below_shift

end StackGlue.Poll
