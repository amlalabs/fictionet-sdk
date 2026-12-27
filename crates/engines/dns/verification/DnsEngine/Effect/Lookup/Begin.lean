import FictionetEngineDns
import DnsEngine.Record.Resolver

/-! # `lookup::begin`, the one place proofs read it

`beginLookup` in the row's own place (`begun`): the request, a fresh clock
and work count, the transmission, round and send logs empty by their counts,
the per-server send counts and send times cleared, the servers in
`unreachable` removed, the transport and EDNS from the request. The
transmission, round and send tables themselves are kept.

`begin_eq` states what it does; this file is the only one that unfolds
`lookup.begin`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

open DnsResolverRecord

/-- Whether a request's EDNS mode turns EDNS on. -/
def ednsOn (m : EdnsMode) : Bool :=
  match m with
  | .Off => false
  | .Optional => true
  | .Required => true

/-- The row after `begin`. -/
def begun (row : Pending S A) (request : Lookup S) (now : U64) (work : U32) (udp : U16)
    (unreachable : U64) : Pending S A :=
  { row with
    request := request
    current := request.question.name
    attempt_count := 0#usize
    removed := unreachable
    round_count := 0#usize
    sent_count := 0#usize
    udp_sends := Array.repeat S 0#u32
    tcp_sends := Array.repeat S 0#u32
    next := now
    server_next := Array.repeat S 0#u64
    remaining := work
    tcp := request.tcp_first
    edns := ednsOn request.edns
    udp_size := udp
    middle_size_tried := false
    preferred := none }

private theorem with_edns (r : Lookup S) (m : EdnsMode) (h : r.edns = m) : { r with edns := m } = r := by
  rw [← h]

/-- The effect of `lookup::begin`. -/
theorem begin_eq (row : Pending S A) (request : Lookup S) (now : U64) (work : U32) (udp : U16)
    (unreachable : U64) :
    lookup.begin row request now work udp unreachable = ok (begun row request now work udp unreachable) := by
  unfold lookup.begin begun
  split <;> rename_i h <;>
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, with_edns request _ h, ednsOn, h]

/-- The parts `begin` sets; it keeps the others. -/
def begunParts : List PendingPart :=
  [.request, .current, .attemptCount, .removed, .roundCount, .sentCount, .udpSends, .tcpSends,
    .next, .serverNext, .remaining, .tcp, .edns, .udpSize, .middleSizeTried, .preferred]

theorem begun_frame (row : Pending S A) (request : Lookup S) (now : U64) (work : U32) (udp : U16)
    (unreachable : U64) :
    ∀ k, k ∉ begunParts → k.Same row (begun row request now work udp unreachable) := by
  unfold begunParts begun
  pending_same

end DnsEffect.Lookup
