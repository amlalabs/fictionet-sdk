import CodecMeaning
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeDiscardedHelpers

theorem match_state_est (st : conn.State) :
    (match st with
     | .Closed => ok (conn.State.Closed, false)
     | .Listen => ok (conn.State.Listen, false)
     | .SynSent => ok (conn.State.SynSent, false)
     | .SynReceived => ok (conn.State.SynReceived, false)
     | .Established => ok (conn.State.Established, true)
     | .FinWait1 => ok (conn.State.FinWait1, false)
     | .FinWait2 => ok (conn.State.FinWait2, false)
     | .CloseWait => ok (conn.State.CloseWait, false)
     | .Closing => ok (conn.State.Closing, false)
     | .LastAck => ok (conn.State.LastAck, false)
     | .TimeWait => ok (conn.State.TimeWait, false)) =
    ok (st, match st with | .Established => true | _ => false) := by
  cases st <;> rfl

theorem match_fin_none (f : conn.Fin) :
    (match f with
     | .None => ok (conn.Fin.None, true)
     | .Queued => ok (conn.Fin.Queued, false)
     | .Sent _ => ok (f, false)) =
    ok (f, match f with | .None => true | _ => false) := by
  cases f <;> rfl

theorem match_idle_off (idl : conn.Idle) :
    (match idl with
     | .Off => ok (conn.Idle.Off, true)
     | .On => ok (conn.Idle.On, false)) =
    ok (idl, match idl with | .Off => true | .On => false) := by
  cases idl <;> rfl

end TcpLayerTopHandshakeDiscardedHelpers
