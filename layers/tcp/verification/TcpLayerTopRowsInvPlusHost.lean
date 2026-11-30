import TcpLayerTopRowsInvPlusHostCommon
import TcpLayerTopRowsInvPlusHostUnblocked
import TcpLayerTopRowsInvPlusHostPullUp
import TcpLayerTopRowsInvPlusHostPullSame
import TcpLayerTopRowsInvPlusHostDeferred
import TcpLayerTopRowsInvPlusHostSettingKept
import TcpLayerTopRowsInvPlusHostSettingFields
import TcpLayerTopRowsInvPlusHostLocalSetting
import TcpLayerTopRowsInvPlusHostStatusObservers
import TcpLayerTopRowsInvPlusHostStepConn
import TcpLayerTopRowsInvPlusHostStatus
import TcpLayerTopRowsInvPlusHostSet
import TcpLayerTopRowsInvPlusHostFlushReset
import TcpLayerTopRowsInvPlusHostPassiveRefused
import TcpLayerTopRowsInvPlusHostActiveFields
import TcpLayerTopRowsInvPlusHostFreshSplice
import TcpLayerTopRowsInvPlusHostFreshPassive
import TcpLayerTopRowsInvPlusHostPassive
import TcpLayerTopRowsInvPlusHostFreshActive
import TcpLayerTopRowsInvPlusHostActive

/-! # `RowsInvPlus` / `TcpTopInvPlus` over the 9 non-data host & lifecycle steps

Discharges `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`) across all
9 non-data host/lifecycle transitions:
1. `unblocked`: `records_unblocked` (exact `RecordsPreserved.unblocked` signature)
   and `unblocked_step_plus`.
2. `release`: `release_of_same_hostLog` (host-log-neutral `Holds.release`).
3. `refused`: `refused_of_same_hostLog` and `refused_upperRefusal_plus`.
4. `pull`: `pull_core_plus`, `pull_step_plus` (exact `TcpTopInvPlus` twin of
   `TcpLayerTopClosePullStep.pull_step`, including `Takes.refused`), and
   `pull_of_same_hostLog`.
5. `deferred`: `deferred_nothing_plus`, `deferred_reset_plus` and
   `deferred_of_same_hostLog` (the prepared-row callback is
   `TcpLayerTopRowsInvPlusPrepare.deferred_row_plus`).
6. `call_status`: `call_status_plus` (exact `RecordsPreserved.call_status` signature).
7. `call_set`: `call_set_plus` (exact `RecordsPreserved.call_set` signature;
   modular on `SettingPreserves` / `SettingWf` / `RowStepOk`).
8. `call_open_passive`: `call_open_passive_plus` (exact
   `RecordsPreserved.call_open_passive` signature).
9. `call_open_active`: `call_open_active_plus` (exact
   `RecordsPreserved.call_open_active` signature).
-/

/-! The parts, each its own module:

- `TcpLayerTopRowsInvPlusHostCommon`: shared same-host-log, refused-call and fresh-slot lifts
- `TcpLayerTopRowsInvPlusHostUnblocked`: unblocked, release and refused
- `TcpLayerTopRowsInvPlusHostPullUp`: pull: the rows witness after a pull up, pull_core_plus and pull_step_plus
- `TcpLayerTopRowsInvPlusHostPullSame`: pull with the same host log
- `TcpLayerTopRowsInvPlusHostDeferred`: deferred, with the lowerDeferred first-handoff arming
- `TcpLayerTopRowsInvPlusHostSettingKept`: SettingRecordsKept and the setting's changed parts
- `TcpLayerTopRowsInvPlusHostSettingFields`: the records fields of apply_setting and RowRecords from RowStepOk
- `TcpLayerTopRowsInvPlusHostLocalSetting`: the implementation-local setting step
- `TcpLayerTopRowsInvPlusHostStatusObservers`: the observers and RowMatchesInc after a STATUS or setting entry
- `TcpLayerTopRowsInvPlusHostStepConn`: the STATUS or setting step on one connection
- `TcpLayerTopRowsInvPlusHostStatus`: call_status over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostSet`: call_set over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFlushReset`: flushing a row's owed reset
- `TcpLayerTopRowsInvPlusHostPassiveRefused`: call_open_passive refused with the port in use
- `TcpLayerTopRowsInvPlusHostActiveFields`: the records fields and RowRecords of an active open
- `TcpLayerTopRowsInvPlusHostFreshSplice`: TcpTopInvPlus after splicing in a fresh opened row
- `TcpLayerTopRowsInvPlusHostFreshPassive`: the fresh passive open
- `TcpLayerTopRowsInvPlusHostPassive`: call_open_passive over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFreshActive`: the fresh active open
- `TcpLayerTopRowsInvPlusHostActive`: call_open_active over TcpTopInvPlus
-/
