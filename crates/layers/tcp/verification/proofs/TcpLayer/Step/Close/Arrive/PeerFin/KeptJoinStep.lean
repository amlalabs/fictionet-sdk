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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Geom
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Quiet.OtherGoKeptJoinStepKept
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Iss.Step
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Quiet.OtherGoKeptJoinFw1Quiet
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait2
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # A peer FIN past the kept one, routed through the kept-join steps

Case (4)(iii) of the peer-`<FIN>` receive (`PeerFinKeptJoinCase`): the row keeps the peer's FIN at
`kf` and accepted text from at or before RCV.NXT, outside `TailGeometry`, reaches the held run
that ends at `kf`; the segment's own FIN lies past `kf`. The run cuts the text at `kf`, joins the
held runs and takes the kept FIN; the segment's FIN is ignored
(`TcpLayerTopCloseArrivePeerFinKeptJoin.arrive_text_fin_past_kept`). The kept-join steps of
`other_go`, widened to `KeptFinOk`, give the `ProcOut`: on ESTABLISHED `KeptJoinCase`
(`keptJoinCase_of_not_tailGeometry`), on FIN-WAIT-1 past our SYN `KeptJoinFw1QuietSlice`, on
FIN-WAIT-1 at SND.UNA = ISS `KeptJoinFw1IssSlice`, on FIN-WAIT-2 `KeptJoinFw2Slice`, any ACK.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinKeptJoinStep PeerFinKeptJoinCase)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinKeptJoinStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **`PeerFinGoPlusStep` on a peer `<FIN>` past the kept one** (`PeerFinKeptJoinCase`), through
the kept-join steps (module docstring). -/
theorem peerFinKeptJoinStep_holds : (PeerFinKeptJoinStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts harv
    hrep hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo
    hrun hcw hkj hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hkept, hpast, hacc, htg, hst2⟩ := hkj
  have hfinOk : KeptFinStepOk c c' sg arv := Or.inr ⟨hfin, hpast⟩
  have hsackArg := runSack_arg_of_take c arv.ce hdec hsg (by rw [← harv]; exact hack)
  have hceF : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed c decoded sg arv.ce = true
      then arv.ce else false) = true → arv.ce = true := by
    intro h0; split at h0
    · exact h0
    · cases h0
  have hceB : arv.ce = true → c.agreed.ecn = .On →
      (if TcpLayerTopCloseArriveClosingLastAck.sackUsed c decoded sg arv.ce = true
        then arv.ce else false) = true :=
    fun h0 hecn => sackUsed_ce_back c decoded sg arv.ce h0 hecn
  obtain ⟨ack, hlift, _, _⟩ := open_go_ack_lift env hgo
  have call : ∀ (S : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) →
      TcpStorageLaws mem → conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival →
      arrive.Seg → U64 → Prop),
      OtherGoKeptStepOf cookieKey deviceMtu S (fun _ _ => KeptFinStepOk) → S M Bf Rn Rw Ow mem laws c c2 c' arv sg ack →
      ∃ ceHon q samp rest inc' urg,
        ProcOut mem laws config key cookieKey deviceMtu s' cs l
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
          (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg :=
    fun S step hS => step hS hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec
      hsg hbts harv hrep hdisc hceF hceB hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk
      hingress hact hgo hrun hlift hsackArg hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda
      hcnt hother hat
  obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  rcases hst2 with hest | hfw1 | hfw2
  · exact call _ TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinStep_kept
      (TcpLayerTopDataArriveOtherGoKeptGeom.keptJoinCase_of_not_tailGeometry hmatch0 env hseg hsyn
        hest hacc (hRows.est_recv_fin at_ c hslot hest) htg)
  · by_cases hiu0 : c.send.iss.val < c.send.una.val
    · exact call _ TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet.otherGoKeptJoinFw1Quiet_kept
        (TcpLayerTopDataArriveOtherGoKeptGeom.fw1JoinGeomCase_holds hmatch0 env hseg hsyn hfw1 hiu0
          hacc (hrec.records.2.1.recv_fin_state.2 hfw1) htg)
    · exact call _ TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep.otherGoKeptJoinFw1Iss_kept
        (TcpLayerTopDataArriveOtherGoKeptGeom.fw1IssJoinGeomCase_holds hmatch0 env hseg hsyn hfw1
          (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)) hacc
          (hrec.records.2.1.recv_fin_state.2 hfw1) htg)
  · exact call _ TcpLayerTopDataArriveOtherGoKeptFinWait2.otherGoKeptJoinFw2_kept
      (TcpLayerTopDataArriveOtherGoKeptGeom.fw2JoinGeomCase_holds hmatch0 env hseg hsyn hfw2 hacc htg)

#print axioms peerFinKeptJoinStep_holds

end TcpLayerTopCloseArrivePeerFinKeptJoinStep
