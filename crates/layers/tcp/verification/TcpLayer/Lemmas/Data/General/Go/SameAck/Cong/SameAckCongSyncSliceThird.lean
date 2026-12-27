import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section TailCold

open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

/-! # `cong_sync` of the processed row on the same-ACK slice (`TcpLayerTopDataGeneralGoSameAckCong`)

The same-ACK host steps (`TcpLayerTopDataGeneralGoSameAckFields`) need the
processed row's `RowMatchesInc.cong_sync`. This module proves that field for the record's new log `inc.log ++ .received x m :: rs`,
where `rs` is the reaction the arrival records.

* `go_slice_cold_kept`: the receive tail after the ACK check keeps the cold
  send state (the loss episode's flight, budget and round, and the previous
  loss window).
* The log observers after an arrival that acknowledges nothing new and its
  reaction entries: `dupAcks`, `inRecovery`, `lossEpisode`,
  `rtoRecoveryPoint`, `congestionNow`, the last ACK window, and the
  congestion-avoidance sums of `rowAvoidanceHistory`.
-/

/-- The receive tail after the ACK check (`heard`, `note_timestamp`, the ECN
steps and the text stage) never writes the cold send state: the processed
row's `send_cold` is the one `arrive_ack_with` returned. -/
theorem go_slice_cold_kept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.send_cold = c2.send_cold ∧ c'.agreed = c2.agreed ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window := by
  let view := fun x : conn.Conn B E =>
    (x.send_cold, x.agreed, x.has_rx_ack_window, x.last_rx_ack_window)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have h2recv : c2.recv = c.recv :=
    (hin hrangeInside).recv_kept
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The ECN steps.
  have v5 : view c5 = view c4 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · rw [h54e]
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  obtain ⟨heq, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have v6 : view c6 = view c5 := by
    dsimp only [view]
    rw [heq]
  have hcl6 : c6.state ≠ .Closed := by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  obtain ⟨ao, at_, ow, rfl⟩ := go_tail_any_row htail htailZ hcl6
  have v7 : view { c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } = view c6 := rfl
  have retained : view { c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } = view c2 := by
    rw [v7, v6, v5, v4, v3]
  obtain ⟨cold, rest⟩ := Prod.mk.inj retained
  obtain ⟨agreed, rest⟩ := Prod.mk.inj rest
  obtain ⟨has, last⟩ := Prod.mk.inj rest
  exact ⟨cold, agreed, has, last⟩

#print axioms go_slice_cold_kept

end TailCold

section SliceField

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `same_ack_cong_sync_slice` for any receive tail that keeps the send state, the
congestion state, the ends, the cold send state, the agreement and the ACK window
record of the row `c2` the ACK check left. -/
theorem same_ack_cong_sync_slice_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {u : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (vcold : c'.send_cold = c2.send_cold) (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (reduced : Bool)
    (hlatch : quietReaction c c' x.t reduced ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' x.t reduced))) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : TcpEffect.AckInside c position :=
    TcpEffect.AckInside.of_out outside (fun h => by cases h)
  have inRangeFacts := inside range
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [Nat.not_lt.mpr unadvanced, ↓reduceIte] at una2
  -- the congestion state
  obtain ⟨cg, hframe, -, hdupq, hnodup, -⟩ :=
    same_ack_quiet_cong lwE env.sacked hlim env.cong env.cold
      (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
      unadvanced hkept
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  have fcw := hframe.cwnd_le
  have fss := hframe.ssthresh_le
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    same_ack_round_cold lwE env.sacked hlim env.cong env.cold
      (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
      unadvanced hkept
  have fmss' := hframe'.mss_kept
  have frec' := hframe'.recover_kept
  have frecov' := hframe'.recovery_kept
  have fdup' := hframe'.duplicate_acks_kept
  let duplicateTest := sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
    c.last_rx_ack_window = sg.window
  have hiff : isDuplicateAck inc.agreed inc.proto x = true ↔
      position = c.send.una ∧ duplicateTest := by
    have issMax := Nat.lt_of_lt_of_le hiu env.una_le_max
    have sender := hm.snd_sync hft issMax
    have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [sender.1]; rfl
    have synced : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [sender.2.2.2.1]
      exact decide_eq_true hiu
    constructor
    · intro dup
      have test := dup
      rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack iss synced hsyn
        (TcpLayerTopDataProcSnd.isDuplicateAck_noFin dup)] at test
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      have ack := test.1.2.trans env.snd_una
      have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft
        hseg hiu hact hack hsyn ack
      exact ⟨same.mp ack, iff.mp dup⟩
    · rintro ⟨positionEq, tests⟩
      exact (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft
        hseg hiu hact hack hsyn (same.mpr positionEq)).mpr tests
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto x then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : position = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq)
        refine ⟨tests.1, tests.2.2.1, ⟨tests.2.2.2.1, tests.2.2.2.2, ?_, ?_, ?_⟩, tests.2.1⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, hd, -, -⟩ := hdupq positionEq hiu tests hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨positionEq, tests⟩))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · have heq := (hnodup (fun ack _ tests => hA ⟨ack, tests⟩)).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [heq, fdup]
  have cold : c2.congestion.round_end = cg'.round_end ∧ ColdKeep c c2 := by
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val
    · exact hq1 duplicate (fun hhas hlast hg =>
        hquiet (same.mpr duplicate.1) ⟨duplicate.2.1, duplicate.2.2.2, ⟨hhas, hlast,
          by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
          by rw [← frec']; exact hg.2.2⟩, duplicate.2.2.1⟩)
    · exact hq2 duplicate
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by rw [cold.1]; exact hround'
  -- the log
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [env.snd_una]; exact hnoadv)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  -- the round's send count: kept, or reset by the SACK blocks with SACK agreed
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    obtain ⟨hpeerOn, hourOn⟩ := hm.agreed_sack_sync hft hest.ne_synSent hest.ne_timeWait
    have hsynsNe : ourSyns inc.proto ≠ [] := by
      intro hnil
      have hnone :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      have hiss1 := (hm.snd_sync hft (by have := env.una_le_max; omega)).1
      rw [hnone] at hiss1; cases hiss1
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    rw [vcold]
    rcases hsent with same | ⟨reset, on⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn on)⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ColdKeep.trans cold.2 (ColdKeep.of_eq vcold)
  refine same_ack_cong_sync_quiet
    (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)))
    (rq := quietReaction c c' x.t reduced) hm hft hestL hact hack hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ roundSent (by rw [vhas, has2]) ?_
    (by
      cases u with
      | none => exact Or.inl rfl
      | some n => exact Or.inr ⟨x.t, n, rfl⟩)
    ?_ hlatch ?_ (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  · rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  · by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
    · left
      refine ⟨?_, hu.1, hu.2.1⟩
      unfold quietReaction; rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
    · right
      refine ⟨x.t, reduced, ?_⟩
      unfold quietReaction; rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
  · -- outside fast recovery the ACK check grows neither cwnd nor ssthresh
    intro hF
    rw [vcong]
    by_cases hA : position = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq)
        refine ⟨tests.1, tests.2.2.1, ⟨tests.2.2.2.1, tests.2.2.2.2, ?_, ?_, ?_⟩, tests.2.1⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, -, -, hnf, -⟩ := hdupq positionEq hiu tests hng
      have hcg : cg.recovery ≠ .Fast := by rw [frecov]; exact hF
      refine ⟨by rw [hnf hcg]; exact fcw, ?_⟩
      rw [heq]
      exact fss
    · obtain ⟨heq, hle⟩ := hnodup (fun ack _ tests => hA ⟨ack, tests⟩)
      refine ⟨hle.trans fcw, ?_⟩
      rw [heq]; exact fss

#print axioms same_ack_cong_sync_slice_tail

/-- `RowMatchesInc.cong_sync` of the processed row on the same-ACK slice when
the arrival starts no fast retransmit (`hquiet`), for the record's new log with
`quietReaction` after the receive. The row facts come from the translated ACK
check (`same_ack_congestion`, `same_ack_round_cold`, the ACK check's detail
spec) and the receive tail (`go_slice_ack_view_with_retransmit`,
`go_slice_cold_kept`). `hlatch` is the case where `inRecovery` reads the
record as the start of fast recovery and the row is not in fast recovery. -/
theorem same_ack_cong_sync_slice (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (reduced : Bool)
    (hlatch : quietReaction c c' x.t reduced ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' x.t reduced))) := by
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact same_ack_cong_sync_slice_tail (u := u) lwB lwE env hm hseg hsyn hack hgo hest vsend vcong
    vends vcold vagr vhas vlast hiu hact hnoadv hquiet hkept hsent reduced hlatch

#print axioms same_ack_cong_sync_slice

end SliceField

section SliceThird

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `cong_sync` on the same-ACK slice when the third duplicate ACK starts fast retransmit -/

/-- `RowMatchesInc.cong_sync` of the processed row on the same-ACK slice when the
arrival is the third duplicate ACK and starts fast retransmit (`hthird`), for the
record's new log with the optional urgent report of the receive (`u`) and then
`lossSuffix`. The row facts come from
the translated ACK check (`same_ack_decision`, `same_ack_walk`,
`duplicate_first_cold`) and the receive tail. One premise remains about the new
loss episode: `hbudget` (the segment budget `init_recovery_budget` sets, half
the flight in SMSS segments, against half the log's outstanding segments). -/
theorem same_ack_cong_sync_slice_third (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfinF : x.seg.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window)
    (reduced : Bool)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t reduced))) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfinF
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  -- the ACK check's row
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have inRangeFacts := inside (TcpEffect.AckInside.of_una_le (le_refl _) env.una_le_max)
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- the fast retransmit
  obtain ⟨ht, hfl, hgd⟩ := hthird
  have hfl' : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl']; exact hfinF)
  have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by simp [hfin0]
  obtain ⟨_, before, same, hbu, hbm, hbi, -, -, -, hframeB, hiffB, hout⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdupT := TcpLayerTopDataGeneralGoReact.same_ack_duplicate_test hseg hfinF hbu hbm hbi hiu ht hfl
  obtain ⟨-, -, -, hfirst, -⟩ := hout
  obtain ⟨-, -, -, hlf, hrecovery, hrecover, hmssB, -⟩ := hfirst hdupT (hiffB.mpr hgd)
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, hround2, hcold2, huna2, hmax2, -, hhas2,
    hlast2, stage, hentry4, hc2cold, hc2cong, _⟩ :=
    same_ack_walk lwE env.sacked hlim env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨d1, d2, d3, d5, d6, d7, _, _⟩ := duplicate_first_cold (by rw [fmss]; exact env.cong.1)
    ⟨ht, hfin0, hhas2.trans gh, hlast2.trans gl⟩ hguard2 (stage.run_of_plain ⟨rfl, hfl, hiu⟩ ht hfin0)
  -- the log
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hisdup : isDuplicateAck inc.agreed inc.proto x = true :=
    (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hak).mpr
      ⟨ht, hfinB, hfl, gh, gl⟩
  obtain ⟨dups4, credit4, mask4, h43⟩ : ∃ dups credit mask, self4 = { self3 with
      incarnation := { self3.incarnation with
        cold_mask := mask,
        send_cold := { self3.send_cold with sack_dups := dups, limited_credit := credit } } } := by
    rcases hentry4 with h | ⟨_, _, dup, enone, -⟩
    · exact h
    · obtain ⟨_, _, _, hs, _⟩ := dup.exists_shape
      rw [hs, d7] at enone; cases enone
  subst h43
  have hc'cong : c'.congestion = self3.congestion := vcong.trans hc2cong
  have hc'cold : c'.send_cold = { self3.send_cold with sack_dups := dups4, limited_credit := credit4 } :=
    vcold.trans hc2cold
  have hlog := third_dup_log_facts hm hft hestL hnew hisdup ⟨g1, g2, g3⟩ (m := m)
  refine same_ack_cong_sync_third
    (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)))
    env hm hft hestL hiu hact hack hnew g1 hlog.1
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong, hmssB]; exact hframeB.1)
    (by rw [vcong]; exact hrecovery) (by rw [vcong, hrecover, hbm])
    (dup_sync_of_eq (by rw [hc'cong, ← hlog.2]; exact d1))
    (by rw [hc'cong, d2]; exact hround2)
    (by rw [vcold, hlf, hbm, hbu])
    (by rw [hc'cold]; exact d3)
    (by rw [hc'cold, d5]; exact hcold2.1) (by rw [hc'cold, d6]; exact hcold2.2.1)
    (by rw [vhas, has2]) ?_ hbudget hak
    (by
      cases u with
      | none => exact Or.inl rfl
      | some n => exact Or.inr ⟨x.t, n, rfl⟩)
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms same_ack_cong_sync_slice_third

/-- **The third duplicate ACK's episode budget** (RFC 5681 section 4.3): above one segment,
the processed row's budget is at most half the old row's data flight (SND.MAX - SND.UNA
without the SYN and FIN octets) in `largest_flight_segment` units, rounded up, and
`largest_flight_segment` is positive. Read from the translated ACK check
(`same_ack_walk`, `duplicate_first_cold`) and the receive tail. -/
theorem same_ack_third_budget (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfinF : x.seg.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window) :
    c2.congestion.recovery = .Fast ∧
    (1 < c'.send_cold.ep_seg_budget.val →
      0 < c.send_cold.largest_flight_segment.val ∧
      c'.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
        c.send_cold.largest_flight_segment.val - 1) /
          c.send_cold.largest_flight_segment.val) / 2) 1) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfinF
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨vcold, -, -, -⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  obtain ⟨ht, hfl, hgd⟩ := hthird
  have hfl' : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl']; exact hfinF)
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, -, -, huna2, hmax2, hkeep2, hhas2,
    hlast2, stage, hentry4, hc2cold, hc2cong, _⟩ :=
    same_ack_walk lwE env.sacked hlim env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨-, -, -, -, _, d7, d8, _⟩ := duplicate_first_cold (by rw [fmss]; exact env.cong.1)
    ⟨ht, hfin0, hhas2.trans gh, hlast2.trans gl⟩ hguard2 (stage.run_of_plain ⟨rfl, hfl, hiu⟩ ht hfin0)
  obtain ⟨dups4, credit4, mask4, h43⟩ : ∃ dups credit mask, self4 = { self3 with
      incarnation := { self3.incarnation with
        cold_mask := mask,
        send_cold := { self3.send_cold with sack_dups := dups, limited_credit := credit } } } := by
    rcases hentry4 with h | ⟨_, _, dup, enone, -⟩
    · exact h
    · obtain ⟨_, _, _, hs, _⟩ := dup.exists_shape
      rw [hs, d7] at enone; cases enone
  subst h43
  have hc'cold : c'.send_cold = { self3.send_cold with sack_dups := dups4, limited_credit := credit4 } :=
    vcold.trans hc2cold
  refine ⟨by rw [hc2cong]; exact d7, ?_⟩
  intro hgt
  rw [hc'cold] at hgt ⊢
  obtain ⟨hpos, hb⟩ := d8 hgt
  obtain ⟨kiss, kfin, kL⟩ := hkeep2
  rw [kL] at hpos hb
  rw [huna2, hmax2, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr kiss,
    TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr kfin] at hb
  exact ⟨hpos, hb⟩

#print axioms same_ack_third_budget

end SliceThird
end TcpLayerTopDataGeneralGoSameAckCong
