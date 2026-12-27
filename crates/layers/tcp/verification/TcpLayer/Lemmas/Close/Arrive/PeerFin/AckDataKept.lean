import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.DataKept
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArrivePeerFinAckDataKept: a peer `<FIN>` keeps an owed `.ackData`'s send facts

The ACK check keeps `AckDataSend` (`ack_ackData_kept`), and the receive tail of a peer `<FIN>`
after it writes neither the send sequence nor the resend (`FinTailKeep`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep)
open TcpLayerTopDataGeneralGoAckDataKept (AckDataSend ack_ackData_kept)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinAckDataKept

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A peer `<FIN>` past the ACK check keeps `AckDataSend`. -/
theorem peerFin_ackData_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (htk : FinTailKeep c2 c') (owed : AckDataSend c) : AckDataSend c' := by
  obtain ⟨next, una, none, iss⟩ := ack_ackData_kept lwB lwE env hgo owed
  exact ⟨by rw [htk.send]; exact next, by rw [htk.send]; exact una,
    by rw [htk.resend]; exact none, by rw [htk.send]; exact iss⟩

end TcpLayerTopCloseArrivePeerFinAckDataKept
