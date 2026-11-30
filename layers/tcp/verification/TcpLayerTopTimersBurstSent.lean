import TcpLayerTopTimersBurstSentBits
import TcpLayerTopTimersBurstSentPlanFacts
import TcpLayerTopTimersBurstSentPlan
import TcpLayerTopTimersBurstSentSentFields
import TcpLayerTopTimersBurstSentColdTail
import TcpLayerTopTimersBurstSentSentTup
import TcpLayerTopTimersBurstSentCursorSteps
import TcpLayerTopTimersBurstSentSentCursor
import TcpLayerTopTimersBurstSentSentWalkPrefix
import TcpLayerTopTimersBurstSentSentWalk
import TcpLayerTopTimersBurstSentSentFacts
import TcpLayerTopTimersBurstSentSynOnly

/-!
# Phase 4 (`TcpLayerTopTimersBurstSent`): `sent_burst_lt`, `offer_burst_le`, `choose_len_burst_le`

Proves:
- `PlanProgress`: exact 5-way progress classification of `output.Conn.plan c = ok (.Segment pl)`
- `sent_burst_lt`: `output.Conn.sent c built now = ok c1 → rowBurstLt now c c1`
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_burst_le`: host `burst`
  never increases during `Tcp.choose_len` (when every row satisfies `BurstRowWf`).
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersBurstSentBits`: timer, arithmetic and flag-bit helpers
- `TcpLayerTopTimersBurstSentPlanFacts`: PlanFacts, PlanKind and PlanCursor
- `TcpLayerTopTimersBurstSentPlan`: the classification of output.Conn.plan: the facts of every plan and the plan walk
- `TcpLayerTopTimersBurstSentSentFields`: the fields after a FIN, Karn's state and the cold tail sent keeps
- `TcpLayerTopTimersBurstSentColdTail`: textColdTail: the cold transmit state of a text send
- `TcpLayerTopTimersBurstSentSentTup`: the tuple step of sent: its timer facts and the sender cursor through it
- `TcpLayerTopTimersBurstSentCursorSteps`: the sender cursor through the other steps of sent
- `TcpLayerTopTimersBurstSentSentCursor`: SentCursor, the cold end of sent and the state sent finishes in
- `TcpLayerTopTimersBurstSentSentWalkPrefix`: the walk prefix of sent: last send and retry fields
- `TcpLayerTopTimersBurstSentSentWalk`: sent_walk
- `TcpLayerTopTimersBurstSentSentFacts`: the burst, the cursor, the FIN frame and the retransmit timer after sent
- `TcpLayerTopTimersBurstSentSynOnly`: a SYN-only send: the row fields a SYN-SENT row's reads name
-/
