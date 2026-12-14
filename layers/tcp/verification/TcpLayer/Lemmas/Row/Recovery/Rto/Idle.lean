import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf

/-!
# No standing RecoveryPoint at an idle established row

`RowRecovery.rto_sync` places a standing `rtoRecoveryPoint` at `recover + 1` with
`SND.UNA <= recover` and `recover + 1 <= SND.MAX`: past SND.UNA. With nothing on the wire
(SND.UNA = SND.MAX) there is no such point, so the point is `none`. A held expiry (the
stall's first segment held by the layer below) reads this.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

variable {deviceMtu : Aeneas.Std.U32}


namespace TcpLayerTopRowRecovery

theorem rtoRecoveryPoint_none_of_idle
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hrec : RowRecovery row inc)
    (four : HasFourTuple row.state) (live : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val) (idle : row.send.una = row.send.max) :
    rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
  have hu := congrArg UScalar.val idle
  have hlt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss matching four live iss_una
    (Nat.le_of_eq hu)
  cases hr : rtoRecoveryPoint inc.agreed (entries inc.log) with
  | none => rfl
  | some rp =>
    have h := hrec.rto_sync four (by omega) rp hr
    omega

end TcpLayerTopRowRecovery

#print axioms TcpLayerTopRowRecovery.rtoRecoveryPoint_none_of_idle
