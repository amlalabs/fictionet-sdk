import TlsInvariant

/-! # TLS endpoint: memory bound (spec done check 1)

For every sequence of inputs, from the peer or from the local user, each
part of the endpoint that input can grow stays under a limit from `Config`.
No hypothesis restricts the inputs: the statement is over every endpoint
`Reachable` from the initial one.

| State | Limit | Where the engine refuses |
| --- | --- | --- |
| `Endpoint.output` | `Config.outputLimit` effects | `Transition.input` takes no input whose effects do not fit |
| `State.incomingFragment` | below 4 + 2^24 octets | a handshake length is 24 bits (RFC 8446 section 4, `CodecFraming`) |
| `State.outgoingFragment` | empty | never filled |
| `State.requestContexts`, `State.requests` | `Config.requestLimit` | `requestChecks` refuses with internal_error (RFC 8446 section 6.2) |
| `State.ticketNonces`, `State.tickets` | `Config.ticketLimit` | `SenderChecks` for a server; a client ignores later tickets (`applyMessage`) |
| `State.localShares` | one per group in `Config.groups` | `Step.share` replaces the share of its group |
| `State.earlySkipped` | `Config.earlySkipLimit` | `ReceiveRecord.skipExceeded` |

The other fields hold one value each: the phase and flags, the traffic
secrets the cryptographic service returns, one saved copy of each hello,
request and certificate of the handshake, and counters. A counter is a
number, and its RFC bound is a premise of the transition that advances it
(`SendRecord.encrypted` and `ReceiveRecord.encrypted` for sequence numbers,
`contentChecks` and `Step.earlyApplication` for early data).
-/

namespace TlsEngine

noncomputable section

/-- One share per configured group. -/
theorem shares_length_le {cfg : Config} {c : State} (bounded : StateBounded cfg c) :
    c.localShares.length ≤ cfg.groups.length := by
  obtain ⟨_, _, _, _, _, _, distinct, known, _⟩ := bounded
  have subset : c.localShares.map Prod.fst ⊆ cfg.groups := by
    intro g member
    obtain ⟨p, inShares, rfl⟩ := List.mem_map.mp member
    exact known p inShares
  have := distinct.length_le_of_subset subset
  simpa using this

/-- Spec done check 1. Whatever the peer and the local user send, in any
order and of any size, the endpoint's growable state stays under the limits
of its configuration. -/
theorem reachable_memory_bound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e) :
    e.output.length ≤ cfg.outputLimit ∧
    e.connection.incomingFragment.length < 4 + 2 ^ 24 ∧
    e.connection.outgoingFragment = [] ∧
    e.connection.requestContexts.length ≤ cfg.requestLimit ∧
    e.connection.requests.length ≤ cfg.requestLimit ∧
    e.connection.ticketNonces.length ≤ cfg.ticketLimit ∧
    e.connection.tickets.length ≤ cfg.ticketLimit ∧
    e.connection.localShares.length ≤ cfg.groups.length ∧
    e.connection.earlySkipped ≤ cfg.earlySkipLimit := by
  obtain ⟨⟨_, _, bounded⟩, output⟩ := reach.inv supported
  have shares := shares_length_le bounded
  obtain ⟨incoming, outgoing, contexts, requests, nonces, tickets, _, _, skipped⟩ := bounded
  exact ⟨output, incoming, outgoing, contexts, Nat.le_trans requests contexts, nonces,
    Nat.le_trans tickets nonces, shares, skipped⟩

#print axioms reachable_memory_bound

end

end TlsEngine
