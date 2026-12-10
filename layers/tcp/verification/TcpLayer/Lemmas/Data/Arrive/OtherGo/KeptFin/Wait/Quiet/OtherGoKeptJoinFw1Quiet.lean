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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Adv.OtherGoKeptJoinFw1AdvPartKept
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Quiet.OtherGoKeptJoinFw1NonAdvKept
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf KeptFinStepOk other_go_procOut_of_procRowOk
  KeptJoinFw1QuietSlice (OtherGoKeptJoinFw1QuietStep cookieKey))
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_bare_snd_sync peerFin_go_acks_new
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin textAckKept_of_not_advancing close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)
open TcpLayerTopDataArriveOtherGoKeptQuiet (kept_quiet_adv_reaction_ok)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `otherGoKeptJoinFw1NonAdv_kept` for the `other_go` FIN premise (`FinOk`). -/
theorem otherGoKeptJoinFw1NonAdv [noCookie : NoCookieKey cookieKey] : OtherGoKeptStepOf cookieKey
    (fun M Bf Rn Rw Ow mem laws c c2 c' arv sg ack =>
      @KeptJoinFw1QuietSlice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∧
        ¬ c.send.una.val < ack.val) :=
  TcpLayerTopDataArriveQuietResidual.OtherGoKeptStepOf.of_keptStep otherGoKeptJoinFw1NonAdv_kept

#print axioms otherGoKeptJoinFw1NonAdv

/-- **The FIN-WAIT-1 kept-join arm of `other_go`** (`KeptJoinFw1QuietSlice`): an ACK at or below
SND.UNA (`otherGoKeptJoinFw1NonAdv`, the row to CLOSING) or past it
(`TcpLayerTopDataArriveOtherGoKeptFinWaitAdv.otherGoKeptJoinFw1AdvPart`, the row to CLOSING or,
when the ACK covers our FIN, TIME-WAIT). -/
theorem otherGoKeptJoinFw1Quiet_kept [noCookie : NoCookieKey cookieKey] :
    OtherGoKeptStepOf cookieKey @KeptJoinFw1QuietSlice (fun _ _ => KeptFinStepOk) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
  by_cases hadv : c.send.una.val < ack.val
  · exact TcpLayerTopDataArriveOtherGoKeptFinWaitAdv.otherGoKeptJoinFw1AdvPart_kept ⟨hslice, hadv⟩
  · exact otherGoKeptJoinFw1NonAdv_kept ⟨hslice, hadv⟩

/-- `otherGoKeptJoinFw1Quiet_kept` for the `other_go` FIN premise (`FinOk`). -/
theorem otherGoKeptJoinFw1Quiet [noCookie : NoCookieKey cookieKey] : (OtherGoKeptJoinFw1QuietStep cookieKey) :=
  match cookieKey, noCookie with
  | _, ⟨rfl⟩ =>
    (TcpLayerTopDataArriveQuietResidual.OtherGoKeptStepOf.of_keptStep otherGoKeptJoinFw1Quiet_kept)

#print axioms otherGoKeptJoinFw1Quiet

end TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet
