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
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Inputs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The CLOSE-WAIT arm of `other_go` by ACK class (`TcpLayerTopDataArriveOtherGoCloseWait`)

RFC 9293 section 3.10.7.4. A CLOSE-WAIT row has taken the peer's FIN
(`TcpLayerTopRowReads.RowReads.recv_fin_state`), so the segment's text is ignored (seventh check,
CLOSE-WAIT STATE: "This should not occur, since a FIN has been received from the remote side.
Ignore the segment text."), and our FIN is not sent. `otherGoCloseWaitStep_holds` proves
`TcpLayerTopDataArriveQuietResidual.OtherGoCloseWaitStep`: the premises of
`dataQuietGoPlusStep_of_arms` make the `Ctx` of
`TcpLayerTopCloseArriveClosingGoClasses` (no crossing SYN,ACK on a synchronized row, the run's
TSval), and `TcpLayerTopCloseArriveClosingGoInputs.closeWait_procOut_all` gives `ProcOut` for
every ACK class.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataArriveQuietResidual (OtherGoCloseWaitStep CloseWaitClassSlice)
open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoCloseWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **The CLOSE-WAIT arm of `other_go`**, every ACK class. -/
theorem otherGoCloseWaitStep_holds : (OtherGoCloseWaitStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot _ hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts _ hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack _ hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hcw : c.state = .CloseWait := hcase
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have H : Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg bytes
      netR decoded sack sack_len ce ack tv :=
    ⟨hrel, hR, hRows, hNB, hDue, hslot, Or.inl hcw, hcs_nm, hmatch0, hrec, env, hnow, hrecv, hdec,
      hsg, hbts, hrep, hdisc,
      (fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase), hce,
      hce_back, hnet, hloc, hdst, hsrc, hrr, hv1, hv2, hrst, hsyn, hack, hingress, hact, hgo, hrun,
      hclk, howed, hstart, hlen, hkey, hturn, hrepo, hadvo, hdm, hda, hcnt, hother, hat, hlift, htv⟩
  exact TcpLayerTopCloseArriveClosingGoInputs.closeWait_procOut_all H hsack

#print axioms otherGoCloseWaitStep_holds

end TcpLayerTopDataArriveOtherGoCloseWait
