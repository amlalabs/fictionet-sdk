import TcpLayerTopDataArriveDuePlusHelpers
import TcpLayerTopDataArriveDuePlusCalmTick
import TcpLayerTopDataArriveDuePlusRtoBackoff
import TcpLayerTopDataArriveDuePlusEcnRelease
import TcpLayerTopDataArriveDuePlusWaiting
import TcpLayerTopDataArriveDuePlusDeferredBackoff
import TcpLayerTopDataArriveDuePlusDueTick
import TcpLayerTopDataArriveDuePlusStillDue
import TcpLayerTopDataArriveDuePlusTop

/-! # Due open-data arrival carrying `TcpTopInvPlus`

Discharges `dataDuePlus` (for open data rows in `.Established`, `.FinWait1`,
`.FinWait2`, `.CloseWait`) and `DataArrivePlus` cleanly over `TcpTopInvPlus`:

1. **Section 1 (`RowRecords` & `RecordsInv` across due open-data ticks):**
   Proves `RowRecords` across every kept tick branch (`TickCalm`,
   `TickRtoBackoff`, unheld/none `TickEcnRelease`, `heldFuture`, and deferred
   waiting RTO backoff for both `unheld` and `heldExpiry`), threading
   `TcpTopInvPlus` across `Tcp.step_clock` + `Tcp.tick_row_for_take` in
   `open_data_due_tick_plus` with zero `plusRecords` assumption.
2. **Section 2 (`dataStillDue_plus` & `open_data_kept_arm_plus`):**
   Re-proves `dataStillDue` over `TcpTopInvPlus` using `DataQuietGoPlusStep`
   (eliminating `challengeCountOk`, `unaIssCrossingOffers`, and
   `OpenDataGoInputs`), and shares the quiet open-data step.
3. **Section 3 (`dataDue_plus_of_residuals`):**
   Composes due open-data arrivals.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataArriveDuePlusHelpers`: open-data state, far-deadline and record-id helpers
- `TcpLayerTopDataArriveDuePlusCalmTick`: open-data RowRecords across a calm due tick
- `TcpLayerTopDataArriveDuePlusRtoBackoff`: open-data RowRecords across an RTO backoff
- `TcpLayerTopDataArriveDuePlusEcnRelease`: open-data RowRecords across an ECN release
- `TcpLayerTopDataArriveDuePlusWaiting`: WaitingRowFields, the idle bounds and RowMatchesInc of a waiting deferred backoff
- `TcpLayerTopDataArriveDuePlusDeferredBackoff`: the deferred waiting RTO backoff keeping TcpTopInvPlus
- `TcpLayerTopDataArriveDuePlusDueTick`: the open-data due tick over TcpTopInvPlus
- `TcpLayerTopDataArriveDuePlusStillDue`: dataStillDue_plus and open_data_kept_arm_plus
- `TcpLayerTopDataArriveDuePlusTop`: dataDue_plus from the residuals
-/
