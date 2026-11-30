import TcpLayerTopHandshakeStatusSetObservers
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetArmIdle
import TcpLayerTopHandshakeStatusSetSetting
import TcpLayerTopHandshakeStatusSetApplySetting
import TcpLayerTopHandshakeStatusSetRowStep
import TcpLayerTopHandshakeStatusSetStepConn
import TcpLayerTopHandshakeStatusSetStepLocal
import TcpLayerTopHandshakeStatusSetStatus
import TcpLayerTopHandshakeStatusSetSet
import TcpLayerTopHandshakeStatusSetChallenge

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.Status` and `TcpHostCall.Set`

Implements two of the five `Phase1Handshake` obligations (parameterized by the
shared `Recoverable` lemma from `TcpLayerTopRecoverable`):
* `call_status`: refused (`call_status_refused`) + live (`host_status_spec` +
  `UserTrace` + `HostLog.hostReads_snoc_existing_conn`).
* `call_set`: refused (`call_set_refused`) + live implementation-local settings
  (`CallsEv.localSetting`) + live RFC-visible settings (`UserTrace` +
  `HostLog.hostReads_snoc_existing_conn`).
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeStatusSetObservers`: trace and IncReopens observers after appending .entry (.user t c) for STATUS or a setting
- `TcpLayerTopHandshakeStatusSetTimes`: ACK deadlines, latest times and entry times over appended calls
- `TcpLayerTopHandshakeStatusSetArmIdle`: the exact arm_idle postcondition
- `TcpLayerTopHandshakeStatusSetSetting`: SettingWf, the setting reads and the per-setting steps
- `TcpLayerTopHandshakeStatusSetApplySetting`: the invariant-preservation spec of conn.Conn.apply_setting and the refreshed cold mask
- `TcpLayerTopHandshakeStatusSetRowStep`: SettingsMatch, RowStepOk and the observations of a setting
- `TcpLayerTopHandshakeStatusSetStepConn`: the TcpTopRel step that updates one live slot with SettingPreserves
- `TcpLayerTopHandshakeStatusSetStepLocal`: the TcpTopRel step for implementation-local Set calls
- `TcpLayerTopHandshakeStatusSetStatus`: Phase1Handshake.call_status
- `TcpLayerTopHandshakeStatusSetSet`: Phase1Handshake.call_set
- `TcpLayerTopHandshakeStatusSetChallenge`: the challenge-ACK policy settings
-/
