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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose.ArriveOpenTickClosed
import (TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep cookieKey)
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.Due.Close.DataKeptArm
import TcpLayer.Lemmas.Data.Arrive.DuePlus.DueTick
import TcpLayer.Lemmas.Data.Arrive.DuePlus.StillDue
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopDataArriveDuePlus: dataDue_plus from the residuals -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickEcnRel
open TcpLayerTopTimersTickHeldFuture
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueClose
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopDataCloseDueCompose
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopCloseArriveDeferredControl
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

section TopPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Compose the selected open-data tick with the closed or kept arrival. -/
theorem dataDue_plus_of_residuals
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (goPlus : (DataQuietGoPlusStep cookieKey))
    [noCookie : NoCookieKey cookieKey] :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b H at_ row target openRow due
  have rel := H.toRel
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  refine arrive_data_transport now b rel target (fun unicast => ?_)
  obtain ⟨cs, reads, rowsPlus, nb, dueBefore⟩ := H.witness
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce := TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_due_to_general_received mem laws s net bytes sy ce now decode find slot openRow due
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl⟩
  have startInvPlus : TcpTopInvPlus mem laws config key none start l h := by
    have startRel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv eqStart rel
    have startRowsPlus := TcpLayerTopHandshakeSynSentDuePlus.rowsInvPlus_of_rowsEquiv eqStart rowsPlus
    have startNB := TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart nb
    have startDue := TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart dueBefore
    exact ⟨startRel.kept, startRel.clock_inv, startRel.host_queue,
      ⟨cs, reads, startRowsPlus, startNB, startDue⟩, startRel.no_wire_close, startRel.no_rtt_cleared, startRel.open_first⟩
  have startRel := startInvPlus.toRel
  have startSlot : SlotSome mem start at_ row := by
    obtain ⟨cnt, hcnt, hlt, hr⟩ := slot
    exact ⟨cnt, same.1.trans hcnt, hlt, (same.2 at_).trans hr⟩
  have startFind : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have startTarget : TargetsRow mem start b at_ row false :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram,
      decode, syns, keep, startFind, startSlot, fin⟩
  have observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) ∧
      SlotSome mem start at_ row ∧ ce_of net dg = ok ce :=
    ⟨proto, dg, src, dst, decoded, hb, addresses, network, datagram, decode, syns, keep,
      startFind, startSlot, readCe⟩
  have publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final) := by
    intro r final run
    have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows }
        net bytes sy ce (effNow s now) =
        Tcp.take_general mem start net bytes sy ce now := by
      exact (TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now).symm
    rw [hb]
    exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s final now proto dg
      addresses network datagram syns readCe (raw.trans (rerun.trans run))
      (unicast _ _ _ _ _ hb addresses network)
  have dueStart : row.timers.wake.val ≤ (effNow start now).val ∧ row.timers.wake.val < seq.FAR.val := due
  obtain ⟨closed, after, current, tickEvents, step, tick, frame, currentSlot, atTime, onTime, branch⟩ :=
    open_data_due_tick_plus startInvPlus now startSlot openRow dueStart
  cases closed with
  | true =>
    rcases branch with ⟨_, curCl, keptRel⟩ | ⟨hf, _⟩
    · exact TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed rel
        (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
          now rel pos (prepareTotal now H)) offerRead openRow
        unicast startRel observed startTarget publicRun step tick frame currentSlot curCl keptRel
        atTime onTime (fun defDue _ _ =>
          fourTuple_deferred_controlOnly_of_plus (h := h) reads rowsPlus
            (fun selected _ last =>
              (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus selected
                last).unheld_deferred)
            ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses,
              network, datagram, decode, syns, keep, find, slot, fin⟩
            (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple openRow) defDue)
    · exact absurd hf (by decide)
  | false =>
    rcases branch with ⟨ht, _⟩ | ⟨_, curState, Hplus1⟩
    · exact absurd ht (by decide)
    · exact open_data_kept_arm_plus goPlus now b openRow due unicast startRel observed startTarget
        publicRun step tick frame currentSlot curState Hplus1 atTime onTime

#print axioms dataDue_plus_of_residuals

end TopPlus

end TcpLayerTopDataArriveDuePlus
