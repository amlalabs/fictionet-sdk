import TcpLayerTopCloseArriveTwClassifyFacts
import TcpLayerTopCloseArriveTwClassifyLiveStep
import TcpLayerTopCloseArriveTwClassifyRel
import TcpLayerTopCloseArriveTwClassifyRej
import TcpLayerTopCloseArriveTwClassifyRst
import TcpLayerTopCloseArriveTwClassifyAckTs
import TcpLayerTopCloseArriveTwClassifyMiss
import TcpLayerTopCloseArriveTwClassifyPaws
import TcpLayerTopCloseArriveTwClassifyClassify

/-! # Phase 3 (close): non-reopen `TIME-WAIT` arrival (`arrive_phase3_timeWait`)

Proves `ArriveObl mem laws config key s l h now b` for any Phase 3 arrival on a
live `TimeWait` row (`isTimeWaitDue = false`, `user_timeout_at` not due) with
`reopenTwScope row seg = false`:
0. `TwPre2GHyp`: facts projected from the active row and its trace.
1. `TwLiveStep` + `take_general_tw_spec`: executes `Tcp.take_with_ce` →
   `Tcp.take_general` → `tick_row_for_take` → `arrive_row_with` (`tick`,
   `arrive_open_with`) → `tx_tos` / `reports_owed`.
2. `TwStayRel`, `TwResetRel`, and `tw_branch_classify`: reduces `arrive_open_with`
   to `arrive_open_general_with` (`arrive_open_with_reduce_spec`) and runs it
   (`arrive_open_general_with_sync_spec`): RST first, then the silent drop of a
   segment missing its TSopt, then PAWS and acceptability (with the zero-window
   allowance), then SYN, no-ACK and ACK with CE applied inside the arrival.
   Constructs the exact `Rx` decision, proves `RecvOk` + `AgreedOk`, and classifies
   every non-reopen `TimeWait` branch into either unified Stay or unified Reset.
3. `finish_tw_stay`: single unified `ArriveObl` finisher for all 9 non-reset
   branches (PAWS RST/non-RST, out-of-window RST/non-RST + `time_wait_again`,
   in-window non-exact RST challenge, in-window SYN challenge, in-window no-ACK,
   in-window ACK `.Drop`, in-window ACK `.Go` + CWR + dup-FIN `enter_time_wait`
   + post-CE `ece_owed`).
4. `finish_tw_reset`: single unified `ArriveObl` finisher for exact-seq `<RST>`
   (2-event burst `[.host (.conn nmId xTag), .queueReport nmId now1.val .aborted]`).
5. `arrive_phase3_timeWait`: top-level assembly.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTwClassifyFacts`: classifier facts and RFC helpers for a TIME-WAIT arrival
- `TcpLayerTopCloseArriveTwClassifyLiveStep`: TwLiveStep and Tcp.take_general on a non-reopen TIME-WAIT row
- `TcpLayerTopCloseArriveTwClassifyRel`: the stay and reset post-state structures and the branch environment
- `TcpLayerTopCloseArriveTwClassifyRej`: the rejected-segment branch
- `TcpLayerTopCloseArriveTwClassifyRst`: the RST branch
- `TcpLayerTopCloseArriveTwClassifyAckTs`: the ACK branch on Timestamps and the Timestamps of a non-processed segment
- `TcpLayerTopCloseArriveTwClassifyMiss`: the out-of-window branch
- `TcpLayerTopCloseArriveTwClassifyPaws`: the PAWS verdict and the CE reduction
- `TcpLayerTopCloseArriveTwClassifyClassify`: the stay and ACK branches and tw_branch_classify (one module: they share the private eceOn_snoc_received)
-/
