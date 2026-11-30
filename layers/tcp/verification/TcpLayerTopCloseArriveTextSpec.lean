import TcpLayerTopCloseArriveTextSpecFinFrame
import TcpLayerTopCloseArriveTextSpecHelpers
import TcpLayerTopCloseArriveTextSpecRingWrite
import TcpLayerTopCloseArriveTextSpecTextOps
import TcpLayerTopCloseArriveTextSpecFrames
import TcpLayerTopCloseArriveTextSpecJoin
import TcpLayerTopCloseArriveTextSpecWriteUncovered
import TcpLayerTopCloseArriveTextSpecHoldEarly
import TcpLayerTopCloseArriveTextSpecBackedFin
import TcpLayerTopCloseArriveTextSpecTakeText
import TcpLayerTopCloseArriveTextSpecFinSplit
import TcpLayerTopCloseArriveTextSpecKeptFinSplit
import TcpLayerTopCloseArriveTextSpecTextSteps
import TcpLayerTopCloseArriveTextSpecInorderKept
import TcpLayerTopCloseArriveTextSpecPendingFin
import TcpLayerTopCloseArriveTextSpecTakeOpen
import TcpLayerTopCloseArriveTextSpecHoldFinMask
import TcpLayerTopCloseArriveTextSpecBackedArrive
import TcpLayerTopCloseArriveTextSpecOpenTotal
import TcpLayerTopCloseArriveTextSpecNonReceiving
import TcpLayerTopCloseArriveTextSpecOpenFrame

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `note_urgent`, `Ring.write`/`write_at`/`extend`, `write_uncovered`, `hold_early`, `join_early_held`, `text_taken`, `take_text`, and `arrive_text`

Covers `arrive.Conn.arrive_text` in `Established`, `FinWait1`, and `FinWait2`
(used by `ArriveOpenFin` when `FIN = true` segments carry payload or `URG`).
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTextSpecFinFrame`: the receive frame and storage of an open FIN arrival and joining the held FIN
- `TcpLayerTopCloseArriveTextSpecHelpers`: machine-integer, slice and ring wrap and extend helpers
- `TcpLayerTopCloseArriveTextSpecRingWrite`: Ring.copy_at, Ring.write_at and Ring.write total specs
- `TcpLayerTopCloseArriveTextSpecTextOps`: note_urgent, record_sack_recent, text_taken and runs_reached total specs
- `TcpLayerTopCloseArriveTextSpecFrames`: TextHostFrame, TextTimerFrame and TakenTimers
- `TcpLayerTopCloseArriveTextSpecJoin`: join_early_held total spec and readback
- `TcpLayerTopCloseArriveTextSpecWriteUncovered`: write_uncovered total spec
- `TcpLayerTopCloseArriveTextSpecHoldEarly`: the receive window, the connection's room and hold_early
- `TcpLayerTopCloseArriveTextSpecBackedFin`: take_text reaching a backed FIN
- `TcpLayerTopCloseArriveTextSpecTakeText`: take_text total spec
- `TcpLayerTopCloseArriveTextSpecFinSplit`: take_text split at the FIN
- `TcpLayerTopCloseArriveTextSpecKeptFinSplit`: take_text split at a kept FIN
- `TcpLayerTopCloseArriveTextSpecTextSteps`: tail frames, OpenTailState, OpenTextStep and KeepTextStep
- `TcpLayerTopCloseArriveTextSpecInorderKept`: an in-order take_text with a kept FIN in an open frame
- `TcpLayerTopCloseArriveTextSpecPendingFin`: arrive_text in order keeps a pending FIN
- `TcpLayerTopCloseArriveTextSpecTakeOpen`: take_text in an open frame
- `TcpLayerTopCloseArriveTextSpecHoldFinMask`: the FIN hold mask
- `TcpLayerTopCloseArriveTextSpecBackedArrive`: arrive_text reaching a backed FIN
- `TcpLayerTopCloseArriveTextSpecOpenTotal`: arrive_text on an open row: total spec with timers and frame
- `TcpLayerTopCloseArriveTextSpecNonReceiving`: arrive_text on a non-receiving row
- `TcpLayerTopCloseArriveTextSpecOpenFrame`: arrive_text in an open frame and the ESTABLISHED timer mask
-/
