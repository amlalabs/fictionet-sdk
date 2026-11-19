import TlsInvariant

/-! # TLS endpoint: memory bound (spec done check 1)

For every sequence of inputs, from the peer or from the local user, the
container counts and pending-fragment length listed below stay bounded.
No hypothesis restricts the inputs: the statement is over every endpoint
`Reachable` from the initial one. The transcripts are bounded separately
(`reachable_transcript_bound`, TlsTranscript). Payload lengths of stored
messages, secrets and other primitive outputs still need their own bounds
before spec done check 1 is complete.

| State | Limit | Where the engine refuses |
| --- | --- | --- |
| `Endpoint.output` | `Config.outputLimit` effects | `Transition.input` takes no input whose effects do not fit |
| `State.incomingFragment` | below 4 + 2^24 octets | a handshake length is 24 bits; the header shows the message is incomplete (RFC 8446 sections 4 and 5.1, `Incomplete`) |
| `State.outgoing` | the unsent effects of one send | `Step.send` and `Step.sendFlight` hold only a suffix of their own effects; every other sending input waits until it is empty (counted per send by `Step.outgoing_le`; its byte bound is the next step of check 1) |
| `State.requestContexts`, `State.requests` | `Config.requestLimit` | `requestChecks` refuses with internal_error (RFC 8446 section 6.2) |
| `State.ticketNonces`, `State.tickets` | `Config.ticketLimit` | `SenderChecks` for a server; a client ignores later tickets (`applyMessage`) |
| `State.localShares` | one per group in `Config.groups` | `Step.share` replaces the share of its group |
| `State.earlySkipped` | `Config.earlySkipLimit` | `ReceiveRecord.skipExceeded` |

The other fields include variable-size byte strings, saved handshake
messages and natural-number counters. Counting one such field as one value
does not establish its memory cost.
-/

namespace TlsEngine

noncomputable section

/-- One share per configured group. -/
theorem shares_length_le {cfg : Config} {c : State} (bounded : StateBounded cfg c) :
    c.localShares.length ≤ cfg.groups.length := by
  obtain ⟨_, _, _, _, _, distinct, known, _⟩ := bounded
  have subset : c.localShares.map Prod.fst ⊆ cfg.groups := by
    intro g member
    obtain ⟨p, inShares, rfl⟩ := List.mem_map.mp member
    exact known p inShares
  have := distinct.length_le_of_subset subset
  simpa using this

/-- Container counts and fragment size, for arbitrary reachable endpoints.
See the module comment for the remaining total-memory obligation. -/
theorem reachable_memory_bound {w : Codec} {k : Crypto} {cfg : Config}
    {e : Endpoint} (reach : Reachable w k cfg e) :
    e.output.length ≤ cfg.outputLimit ∧
    e.connection.incomingFragment.length < 4 + 2 ^ 24 ∧
    e.connection.requestContexts.length ≤ cfg.requestLimit ∧
    e.connection.requests.length ≤ cfg.requestLimit ∧
    e.connection.ticketNonces.length ≤ cfg.ticketLimit ∧
    e.connection.tickets.length ≤ cfg.ticketLimit ∧
    e.connection.localShares.length ≤ cfg.groups.length ∧
    e.connection.earlySkipped ≤ cfg.earlySkipLimit := by
  obtain ⟨⟨_, _, bounded⟩, output⟩ := reach.inv
  have shares := shares_length_le bounded
  obtain ⟨incoming, contexts, requests, nonces, tickets, _, _, skipped⟩ := bounded
  exact ⟨output, incoming, contexts, Nat.le_trans requests contexts, nonces,
    Nat.le_trans tickets nonces, shares, skipped⟩

#print axioms reachable_memory_bound

end

end TlsEngine
