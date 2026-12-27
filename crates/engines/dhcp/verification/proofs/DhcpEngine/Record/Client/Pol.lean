import DhcpBehavior

/-! # The client's retransmission strategy

`pol` is the delay `Client.schedule_retry` (`crates/engines/dhcp/src/lib.rs`) puts
before retransmission `k`: the center `retryCenter k` (4 s doubled, at most
64 s, RFC 2131 §4.1), less one second, plus a draw from 0 to 2000 ms. Read
over a 32-bit random word `w`, the draw is `w mod 2001`. -/

namespace DhcpClientView

/-- `retryCenter`: before retransmission `k`, 4 s doubled, at most 64 s. -/
def retryCenter (k : Nat) : Nat := min (4000 * 2 ^ k) 64000

/-- The client's retransmission strategy (RFC 2131 §4.1): the center less
one second, plus the draw (`Client.schedule_retry`, whose draw is at most
2000). -/
def pol : Dhcp.Backoff := fun k w => retryCenter k - 1000 + w.toNat % 2001

end DhcpClientView
