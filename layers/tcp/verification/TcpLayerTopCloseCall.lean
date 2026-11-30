import TcpLayerTopCloseCallLists
import TcpLayerTopCloseCallObservers
import TcpLayerTopCloseCallRowRecords
import TcpLayerTopCloseCallSync
import TcpLayerTopCloseCallRecords

/-! # Phase 3 (close): full `call_close` (`HostQ.Close` in all states)

Combines `TcpLayerTopCloseStale.call_close_stale` (stale name or `Closed` row)
with live-row `CLOSE` (RFC 9293 §3.10.4):
* Refusals (`r.send.fin ≠ .None` or `ClosingState r.state`): refused with
  `ConnectionClosing` via `TcpLayerTopCloseStale.callObl_refused`.
* `Listen` (`r.send.fin = .None`): closes the row (`queued = 0` via
  `queued_zero_of_listen`), logs `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `r.send_buffer.len = 0`): closes the row
  (`queued = 0` via `RowMatchesInc.written_eq`), logs
  `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `0 < r.send_buffer.len`): closes the row,
  flushes send buffer, queues `CloseReport::Closing` (`0 < queued` via
  `written_eq` + `send.max ≤ send.iss + 1`), logs
  `[.user t .close, .wire (.closed t .userClose), .queueReport nm t .closing]`.
* `SynReceived`, `Established` (with `arm_idle` on `Established → FinWait1`),
  and `CloseWait` (`r.send.fin = .None`): queues `Fin::Queued`, logs
  `[.user t .close]`, keeping the row live and preserving `TcpTopRel`.

Works for ALL valid configs, arenas, memory, and keys.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseCallLists`: prefix and head list facts, peer SYNs, listening and the timer wake
- `TcpLayerTopCloseCallObservers`: the Entry observers a .user t .close entry keeps
- `TcpLayerTopCloseCallRowRecords`: the row records over a live CLOSE
- `TcpLayerTopCloseCallSync`: call_close on a synchronized row
- `TcpLayerTopCloseCallRecords`: call_close with the records, in every state
-/
