import TcpLayerTopHandshakeOpenHelpers
import TcpLayerTopHandshakeOpenEraseAbort
import TcpLayerTopHandshakeOpenTsOffset
import TcpLayerTopHandshakeOpenFlushReset
import TcpLayerTopHandshakeOpenPassiveRefused
import TcpLayerTopHandshakeOpenFreshPassive
import TcpLayerTopHandshakeOpenPassive
import TcpLayerTopHandshakeOpenFreshActive
import TcpLayerTopHandshakeOpenActive

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.OpenPassive` and `TcpHostCall.OpenActive`

Implements two more of the five `Phase1Handshake` obligations. Each `OnTime`
comes from its own premise (the old log recoverable at the call's clock), and
each closed incarnation's ACK clause from the new log's own `Recoverable`:
* `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on a `Closed` row with
  `Reset.Owed`, emitting `CallsEv.flushAbort` and preserving `TcpTopRel`.
* `call_open_passive_refused_port_in_use`: `PortInUse` refusal emitting
  `HostEv.refused ... .portInUse`.
* `call_open_passive_impl`: complete `CallObl` for `TcpHostCall.OpenPassive`
  (all refusal branches + optional `flush_row_reset` + fresh passive OPEN).
* `call_open_active_impl`: complete `CallObl` for `TcpHostCall.OpenActive`
  (all 7 refusal branches + optional `flush_row_reset` + fresh active OPEN).
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeOpenHelpers`: Ends, Bound, Owed, ColdMaskSound and the refusal specs of OPEN
- `TcpLayerTopHandshakeOpenEraseAbort`: eraseFirstAbort list helpers
- `TcpLayerTopHandshakeOpenTsOffset`: the Timestamps offset and TcpTopRel after setting it
- `TcpLayerTopHandshakeOpenFlushReset`: Tcp.flush_row_reset on a CLOSED row with Reset.Owed
- `TcpLayerTopHandshakeOpenPassiveRefused`: OPEN passive refused with the port in use
- `TcpLayerTopHandshakeOpenFreshPassive`: the fresh passive OPEN on a CLOSED slot without a reset
- `TcpLayerTopHandshakeOpenPassive`: the complete CallObl for OpenPassive
- `TcpLayerTopHandshakeOpenFreshActive`: the fresh active OPEN on a CLOSED slot without a reset
- `TcpLayerTopHandshakeOpenActive`: the complete CallObl for OpenActive
-/
