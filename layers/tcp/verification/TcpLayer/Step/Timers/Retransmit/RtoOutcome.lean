import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! # Phase 4 `output.Conn.retransmit_timeout` specification (`TcpLayerTopTimersRetransmit`)

All four branches: `restore_time_wait`, `listen_again`, R2 `close_row`, and the
non-closing RTO backoff.
-/

/-! ## 4. `output.Conn.retransmit_timeout` -/

/-- Branch outcome classification for `output.Conn.retransmit_timeout`. -/
inductive RtoOutcome {B E : Type} (row : conn.Conn B E) (now : U64) where
  /-- R2 reached on a TIME-WAIT-reopened `SynReceived`: restored to `TimeWait`. -/
  | restoreTimeWait (row' : conn.Conn B E)
  /-- R2 reached on a passive `SynReceived`: returned to `Listen`. -/
  | listenAgain (row' : conn.Conn B E)
  /-- R2 reached on any other connection: closed with `CloseReport.Aborted`. -/
  | closeR2 (row' : conn.Conn B E)
  /-- Non-closing RTO backoff: SACK/Karn/ECN-hold cleared, CC/RTT backed off, timer re-armed. -/
  | backoff (row' : conn.Conn B E) (zwp : Bool) (c' : congestion.Congestion)
      (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)

end TcpLayerTopTimersTickRto
