import Obligations

/-! # TCP host requirement coverage

These theorems refer to the complete Aeneas translation imported by
`HostIndex`, including the checked cache and the shared endpoint table.
`TcpHostProofs.host_obligations` collects the routing and service results.
It does not assert a whole-host transition refinement.

| Requirement | Concrete theorem and scope |
| --- | --- |
| RFC 9293 section 3.9.1.1, socket identities | `addressOf_injective`, `pairOf_injective`, `incoming_pair`: the actual IP addresses and codec ports identify the spec pair injectively. |
| RFC 9293 section 3.9.1.1, passive OPEN and endpoint ownership | `bind_spec`, `bind_listeners_ok`: shared bind errors and allocation, one initialized listener row, and preserved `TcpHostSpec.ListenersOk`. `unbind_spec` identifies the exact row removed and the subsequent passive-origin detach. |
| RFC 9293 section 3.9.1.1, active OPEN source and endpoint selection | `local_for_named_spec`: IP or the named source, family and locality checks, group and directed-broadcast refusal, and the exact named port. `suitable_spec` and `connect_port_spec`: the whole pair must be absent, no listener may overlap, and ephemeral selection is Algorithm 3. Whole connect preservation is OPEN below. |
| RFC 9293 section 3.10.7, host demultiplexing | `locate_spec`, `find_spec`, `lookup_spec`, `listener_for_spec`, `receive_route`: cache-independent map lookup, live rows before listeners, exact endpoint lookup, backlog gating, and dispatch to that row with `Below.Segment`, LISTEN, or CLOSED. `receive_nonlocal`, `receive_invalid`, `drop_spec`: rejected envelopes change only their drop counter outside quiet time. |
| RFC 9293 section 3.10.7.1, CLOSED | `closed_report` reuses `TcpEngineRefines.reset_reply_spec`: every newly made report carries exactly `TcpSpec.resetReply`. `closed_ignores_reset`: no reply to RST. An already occupied report slot is retained. |
| RFC 9293 section 3.10.7.2, LISTEN | `listen_control_spec`: RST ignored, ACK sent through CLOSED, a segment without SYN ignored. `listener_for_spec` reads backlog and half-open counts from the selected row. SYN creation and the connection's concrete passive-open step remain OPEN. |
| RFC 9293 section 3.4.1 and RFC 6528 section 3, ISS | `iss_spec`, `iss_hash_spec`: the actual shared hash followed by `Services.iss` yields `(now * 250 + hash) mod 2^32` for every `u64` clock value. `iss_source_spec` gives `wireSeq ((IssSource.forPair source pair).at now)` for every keyed pair function. This arithmetic equality is not a proof of cryptographic unpredictability. |
| RFC 6056 section 3.3.3, ephemeral ports | `bind_spec`, `connect_port_spec`: the shared `EndpointsProofs.select_port_spec` supplies Algorithm 3's exact port and cursor, with the host's complete-pair and listener-overlap suitability predicate. |
| IP service boundary, in UDP's layout | `source_address_spec`, `max_sizes_spec`, `advise_spec`: exact arguments and replies; advice occupies the pending slot and is acknowledged unchanged. |

All theorem names above are in `TcpHostProofs` unless qualified otherwise.
Each new theorem prints its axioms in its defining module.

OPEN:

* The constructor must establish the host relation, including the size
  invariant `M.val ≤ H.val / 2`. The requested row/map conditions alone
  constrain current occupancy, not table capacity. A successful insert
  into a larger table can exceed `HashedRel.capacity`. Therefore no
  unconditional `connect_spec` preserving that relation is asserted.
* Whole concrete active and passive connection steps, their source-world
  laws and their composition through `above`, `below`, and `after` await
  the per-connection theorems. `RelOver` is the field-free extension hook;
  no connection-step assumption is hidden in `Rel` or `Obligations`.
* `TcpSpec.Listener` does not carry backlog or half-open counts, and
  `TcpSpec.Host` has no command-answer, report, or pending-advice slots.
  `HostView` supplements the protocol records with those observations.
  In particular, a full backlog takes the concrete CLOSED route, whereas
  `TcpSpec.Host.receive` has no backlog gate. `receive_route` proves exact
  concrete dispatch and does not claim an unequal protocol transition.
  The externally supplied `TcpEngineSpec.HostEngine` now formalizes the
  backlog adapter with parked listeners and receive followed by passive
  OPEN; its step and run refinements are proved there. Connecting these
  concrete rows to that adapter remains OPEN.
* A full transition theorem for unbind must compose its passive-origin
  detach with the per-row relation. `unbind_spec` exposes that operation
  explicitly rather than pretending connections are unchanged.
* The numeric ISS and port-selection results do not establish the secrecy
  or PRF security of a host's entropy source (`TcpSpec.IssSource.Keyed`).
  They use the actual shared hash computation and do not substitute an
  unconstrained hash assumption.

The detailed obstruction notes are in the host lane's requested notes file.
-/
