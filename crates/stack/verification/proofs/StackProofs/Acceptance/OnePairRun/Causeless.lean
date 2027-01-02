import StackProofs.Acceptance.OnePairRun.Segments
import StackProofs.Acceptance.OnePairRun.Rules

/-! # A path that gets smaller for no cause

The host writes "ab" and sends it. After 5 ms, with no ICMP message and no refusal, it takes its path to carry 21 octets, and sends "a"
and "b" again. Nothing was acknowledged, no timer expired, and the congestion window stays. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

def abOctets : Bytes := [230, 223, 0, 80, 39, 226, 104, 16, 62, 124, 134, 223, 80, 24, 8, 0, 245, 231, 0, 0, 97, 98]
def againB : Bytes := [230, 223, 0, 80, 39, 226, 104, 17, 62, 124, 134, 223, 80, 24, 8, 0, 245, 73, 0, 0, 98]

def causeless : List (Entry Unit) :=
  [.user 0 (.openActive none false none),
   .sourceSelected 0 (.v4 0x0a000001#32),
   .user 0 (.send [97, 98] false true),
   .sent (sent 0 2048 synOctets synOptions) sendMore,
   .received (came 0 2048 synAckOctets synOptions 1048348383 true) recvMore,
   .rtt 0 0,
   .congestion 0 cwnd0,
   .sent (sent 0 2048 abOctets []) sendMore,
   .wire (.pathMtuReduced 5 21),
   .congestion 5 { cwnd0 with smss := 1 },
   .sent (sent 5 2048 aOctets []) sendMore,
   .sent (sent 5 2048 againB []) sendMore]

/-- The settings of this stack's hosts. -/
def asked (secret : Nat) : LocalConfig := { config 669149199 secret with delayedPathMtuRetry := true }

/-- **The rule for the path refuses it**: the last segment stands before the reduction, and no cause. -/
theorem causeless_refused : ¬ IcmpPathMtuOk (asked 0) agreed causeless := fun ok => by
  obtain ⟨j, before, cause⟩ := ok.2 8 5 21 rfl
  obtain rfl : j = 7 := by omega
  rcases cause with ⟨_, cause⟩ | cause <;> cases cause

end StackAccept.OnePair

#print axioms StackAccept.OnePair.causeless_refused
