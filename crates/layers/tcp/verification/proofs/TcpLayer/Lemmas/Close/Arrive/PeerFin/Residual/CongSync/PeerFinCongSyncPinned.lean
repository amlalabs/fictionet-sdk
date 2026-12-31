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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOpenCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.QuietOfMaskClear
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvanceUnaInnerFast
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

section AdvCongAny

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGoAdvCong (headEs headEs_quiet3)

open TcpLayerTopDataGeneralGoAdvCongCc
  (LossKeep adv_open_congestion_cc adv_ece_congestion adv_cong_sync_open_cc
   adv_cong_sync_quiet adv_prev_loss_proc cc_ack_of
   PartialAck FullAck adv_fast_congestion adv_cong_sync_partial adv_cong_sync_full
   adv_prev_loss_partial adv_prev_loss_full
   advEntered entryReaction adv_entry_row adv_cong_sync_entry
   adv_prev_loss_finish adv_prev_loss)

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopDataArriveQuietInputs (est_adv_saved_loss_flight)

/-- **Full advancing-ACK `Fld.cong_sync` on a bare peer `<FIN>` in any open-data state**
(ESTABLISHED, CLOSE-WAIT, FIN-WAIT-1, FIN-WAIT-2 past our SYN, `c.send.una.val < ack.val`), for
any receive tail that keeps the ACK check's send and congestion state (`FinTailKeep c2 c'`):
across ALL four advancing-ACK congestion paths — ordinary outside recovery without ECE
(`adv_open_congestion_cc` + `adv_cong_sync_open_cc`), outside recovery with ECN+ECE
(`adv_ece_congestion` + `adv_cong_sync_quiet`), partial/full ACK in fast recovery
(`adv_fast_congestion` + `adv_cong_sync_partial` / `adv_cong_sync_full`), and SACK recovery
entry `advEntered` (`adv_entry_row` + `adv_cong_sync_entry` with `entryReaction`, the episode's
segment budget from `adv_entry_budget` over the record's `FlightCover`); `hsaved` from
`est_adv_saved_loss_flight`, SND.UNA after the arrival from `go_snd_sync_open`. -/
theorem peerFin_est_bare_adv_cong_sync_any
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {t : Nat} {optRtt : Option Nat} {reduced : Bool} {ceHon : Bool}
    {samp : Option UInt32} {q : List UInt32} {optUrg : Option Nat}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htkS : c'.send = c2.send) (htkC : c'.congestion = c2.congestion)
    (htkCold : c'.send_cold = c2.send_cold) (htkA : c'.agreed = c2.agreed) (htkE : c'.ends = c2.ends)
    (htkW : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (htkL : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hft' : HasFourTuple c'.state) :
    let x := openRx c c.now.val bts arv .process ceHon q samp
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
          entryReaction c' t reduced)))) := by
  intro x
  have hft : HasFourTuple c.state := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> trivial)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnsr : c.state ≠ .SynReceived := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hntw : c.state ≠ .TimeWait := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := inside hrangeInside
  have iss2 := inRangeFacts.iss_kept
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htkS, una2']
  have hmx : c'.send.max = c.send.max := by rw [htkS, max2]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htkS, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hopen
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 := go_snd_sync_open (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hft
    hntw (Or.inl hiu) hshift hseg hsyn hack rfl rfl hgo htkS hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hua] at h1
    exact h1
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hwin : c'.has_rx_ack_window = true := by rw [htkW, has2]
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [htkL, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  have hfl_lt : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  constructor
  · intro hno_ent
    by_cases hF : c.congestion.recovery = .Fast
    · have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro hF2
        by_contra hgt
        exact hno_ent ⟨hF2, fun h => by omega⟩
      have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        have := env.max_lim; have := hsaved hF
        have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
        omega
      obtain ⟨part, full, round⟩ := adv_fast_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        hnsr hntw hiu hgo hlift hadv
        hrange.2 hF env.cold hsum hquiet
      by_cases hp : ack.val ≤ c.congestion.recover.val
      · have pa := PartialAck.view_right (part hp) htkC htkCold
        have k := pa.2.2.2.2.2.2.1
        refine adv_cong_sync_partial hmatch0 hft hestL rfl hack hnew hF pa
          (by rw [htkCold]; exact round hp) (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hmx (by rw [htkA, agr2])
          (by rw [htkE, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_partial hmatch0 hft hestL hF hnew (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hfl_lt k.2.2.2.2.1 k.2.2.2.2.2
      · have hgt : c.congestion.recover.val < ack.val := by omega
        have fa : FullAck c c' c'.send.una := by
          rw [hua]; exact FullAck.view_right (full hgt) htkC htkCold
        refine adv_cong_sync_full hmatch0 hft hestL rfl hack hnew hF fa (by rw [hua]; exact hgt)
          huna'' (by rw [hua]; exact hrange.2) hmx (by rw [htkA, agr2])
          (by rw [htkE, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_full hmatch0 hft hestL hF (hsaved hF) hnew env.snd_nxt fa
          (by rw [hua]; exact hgt) (by rw [hua]; exact hrange.2) huna'' env.flight_le
    · have hquiet : c2.congestion.recovery ≠ .Fast := fun hF2 => hno_ent ⟨hF2, fun h => hF h.1⟩
      by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
      · obtain ⟨ce_cg, frame, -, round, hc2, hk2⟩ := TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_ece_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim env.cong
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF hece_on.1 (by rw [← hseg.flags]; exact hece_on.2)
          hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htkCold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        have hcg' : c'.congestion = { ce_cg with duplicate_acks := 0#u64, recovery := .None } :=
          htkC.trans hc2
        have hprevL := adv_prev_loss_proc (l := l) (nm := slotRecordId at_ c) (m := m) (t := t)
          (optRtt := optRtt) (optUrg := optUrg)
          (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hua]; exact hadv)
          (by rw [hua]; exact hrange.2) (by rw [hua]; exact huna') hfl_lt hk'
        exact adv_cong_sync_quiet hmatch0 hft hestL rfl hack hnew hF
          (by rw [hcg']; exact frame.mss_kept) (by rw [hcg']) (by rw [hcg']; exact frame.recover_kept)
          (by rw [htkC]; exact hquiet) (by rw [hcg']; exact frame.ssthresh_le)
          (Or.inr (by rw [hcg']; exact frame.cwnd_le)) (by rw [hcg']; exact round)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htkA, agr2]) (by rw [htkE, ends2]) hprevL hwin hlastw hfl_lt
          hntw
      · have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
          cases he : c.agreed.ecn with
          | Off => exact Or.inl rfl
          | On =>
            cases hf : x.seg.header.flags.ece with
            | false => exact Or.inr rfl
            | true => exact absurd ⟨he, hf⟩ hece_on
        obtain ⟨bytes', _, r, cg, hcg, hc2, hk2, -, _⟩ := TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ adv_open_congestion_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim env.cong.1
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htkCold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        exact adv_cong_sync_open_cc hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
          (by rw [htkC, hc2]; exact TcpLayerTopDataGeneralGoAdvCongCc.cc_ack_hyAcked_of hcg) (by rw [htkC]; exact hquiet)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htkA, agr2]) (by rw [htkE, ends2]) hk' hwin hlastw hfl_lt
          hntw
  · intro hent
    have hsum : c.congestion.recovery = .Fast →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      intro hF
      have := env.max_lim; have := hsaved hF
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega
    obtain ⟨r0, r1, r2, -, r4, r5, r6, r7, r8, -, -, -⟩ := adv_entry_row
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      hnsr hntw hiu env.next_lim env.send_shift
      hgo hlift hadv hrange.2 env.cold hsum hent
    obtain ⟨-, -, -, -, -, o6, o7, o8, o9, -, -, o12⟩ := hmatch0.cong_sync hft hestL
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hmatch0.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
    -- the receive ends any RTO recovery point: it covers `recover`
    have hrto1 : rtoRecoveryPoint inc.agreed (entries inc.log ++ [Entry.received x m]) = none := by
      have hrp : rtoRecoveryPoint inc.agreed (entries inc.log ++ [Entry.received x m]) =
          (match rtoRecoveryPoint inc.agreed (entries inc.log) with
          | none => none
          | some rp => if (acksNew inc.agreed (proj (entries inc.log)) x &&
              le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una) = true
              then none else rtoRecoveryPoint inc.agreed (entries inc.log)) := by
        unfold rtoRecoveryPoint
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hrp]
      cases hr : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none => rfl
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hun := o9.1 (by rw [hr]; simp)
        have hle32 : le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una =
            true := by
          have hp : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR]
          exact TcpLayerTopDataGeneralGoAdvCongCc.le32_ofNat_of_le _ _ r5 (by have := env.flight_le; omega)
        dsimp only
        simp only [show proj (entries inc.log) = inc.proto from rfl, hnew, hle32, Bool.and_self,
          ↓reduceIte]
    -- the row just before the entry, as `c'` with the pre-entry congestion and cold state
    have mkX : ∀ bE : conn.Conn Bf Rn, ∃ x' : conn.Conn Bf Rn,
        x'.congestion = bE.congestion ∧ x'.send_cold = bE.send_cold ∧ x'.send = c'.send ∧
          x'.agreed = c'.agreed ∧ x'.ends = c'.ends ∧ x'.state = c'.state ∧
          x'.has_rx_ack_window = c'.has_rx_ack_window ∧
          x'.last_rx_ack_window = c'.last_rx_ack_window := fun bE =>
      ⟨{ c' with incarnation.congestion := bE.congestion, incarnation.send_cold := bE.send_cold },
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- the entry's step from the pre-entry row (`entry_cong_sync_step`)
    have finish : ∀ bE x' : conn.Conn Bf Rn,
        x'.congestion = bE.congestion → x'.send_cold = bE.send_cold → x'.send = c'.send →
        x'.agreed = c'.agreed → x'.ends = c'.ends → x'.state = c'.state →
        x'.has_rx_ack_window = c'.has_rx_ack_window →
        x'.last_rx_ack_window = c'.last_rx_ack_window →
        Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' x'
          (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
            [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
              x'.congestion.mss.val⟩]))) →
        bE.congestion.recovery = .None → bE.congestion.duplicate_acks = 0#u64 →
        c2.congestion.mss = bE.congestion.mss →
        c2.congestion.round_end = bE.congestion.round_end →
        c2.send_cold.prev_loss_start = bE.send_cold.prev_loss_start →
        c2.send_cold.prev_loss_end = bE.send_cold.prev_loss_end →
        c2.recovery_exit = some ⟨bE.congestion.cwnd, bE.congestion.ssthresh, bE.congestion.mss⟩ →
        Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
          (procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
            entryReaction c' t reduced))) := by
      intro bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre hrecX hdupX e1 e3 e9 e10 eX
      set hs1 : List (Entry Msg) := headEs t optRtt optUrg ++
        [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩] with hs1d
      have hex : exitCong c2 = some ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩ := by
        unfold exitCong; rw [eX, hxc]; rfl
      have hlog : procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
            entryReaction c' t reduced)) =
          procInc (procInc inc (Entry.received x m :: hs1)) (entryReaction c' t reduced) := by
        rw [hex, hs1d]
        simp [TcpLayerTopDataGeneralGoLog.procInc, burstEs, headEs, TcpLayerTopDataProcBurst.optEntry,
          TcpLayerTopDataProcBurst.optCwnd]
      rw [hlog]
      have hneu1 : ∀ e ∈ hs1, TcpLayerTopDataGeneralGoAdvCong.Neutral e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
        · rw [List.mem_singleton] at he
          exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from Or.inr (Or.inr ⟨_, _, he⟩)).neutral
      have hprojH1 : proj hs1 = [] := by
        unfold proj
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        rcases List.mem_append.mp he with he | he
        · rcases (headEs_quiet3 t optRtt optUrg e he).1 with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ |
            ⟨t, c, rfl⟩ <;> rfl
        · rw [List.mem_singleton] at he; subst he; rfl
      have hpro : (procInc inc (Entry.received x m :: hs1)).proto = inc.proto ++ [.received x] := by
        rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojH1, List.append_nil]
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hxmax : x'.send.max = c.send.max := by rw [hxs, hmx]
      refine TcpLayerTopDataGeneralGoAdvCongCc.entry_cong_sync_step hpre (by rw [hxst]; exact hft')
        ?_ (by rw [hxc]; exact hrecX) (by rw [hxc]; exact hdupX) ?_ ?_ ?_ ?_ ?_ ?_
        (by rw [hxs]) (by rw [hxs]) (by rw [hxa]) (by rw [hxe]) ?_ ?_ (by rw [htkC]; exact r0) ?_ ?_ ?_ ?_ ?_ ?_
        (by rw [hxw]) (by rw [hxl]) ?_
      · rw [hpro]
        exact TcpLayerTopHandshakeTickTrace.established_mono _ _ _ hestL
      · show rtoRecoveryPoint inc.agreed _ = none
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
          show entries inc.log ++ Entry.received x m :: hs1 =
            (entries inc.log ++ [Entry.received x m]) ++ hs1 by simp,
          TcpLayerTopDataGeneralGoAdvCong.rtoRecoveryPoint_append_neutral _ _ _ hneu1, hrto1]
      · rw [hpro, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2, hxmax]
        exact env.snd_nxt
      · rw [hpro, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
        exact hiss
      · rw [hpro, hxuna]; exact huna'
      · rw [hxuna, hxmax]; exact r6
      · rw [hxuna, hxmax]; have := env.flight_le; omega
      · rw [htkC, hxc]; exact e1
      · rw [htkC]; exact r2
      · rw [htkC, r4, hxmax]
      · rw [htkC, hxc]; exact e3
      · rw [htkCold, r7, hxmax, hxuna]
      · rw [htkCold]; exact r8
      · rw [htkCold, hxk]; exact e9
      · rw [htkCold, hxk]; exact e10
      · have hb := TcpLayerTopDataArriveQuietResidual.adv_entry_budget (rest := hs1) (m := m) (bufLaw laws)
          (runsLaw laws) env hmatch0 hrec.records.1.flight_cover hft hnsr hntw hiu hgo hlift hadv hsaved
          huna' hprojH1 htkCold hent
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        exact hb
    by_cases hF : c.congestion.recovery = .Fast
    · -- a full ACK ends fast recovery (R1: the exit values), then the entry
      have hgt : c.congestion.recover.val < ack.val := by
        by_contra h
        exact hent.2 ⟨hF, by omega⟩
      obtain ⟨ece, bE, d, -, full, -, xuna, xmax, -, -, tail, branch, -, xfin⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw hiu hgo hlift hadv hrange.2 hF env.cold (hsum hF)
      obtain ⟨f1, f2, f3, f4, f5, -, -, f8, f9, -⟩ := full hgt
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [f3]; exact env.cong.1) f1 f4 xuna xmax
          hadv tail hent.1 (branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id) xfin.1
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hfa : TcpLayerTopDataGeneralGoAdvCongCc.FullAck c x' x'.send.una := by
        rw [hxuna]; exact TcpLayerTopDataGeneralGoAdvCongCc.FullAck.view_right (full hgt) hxc hxk
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp
        (by rcases o6.mp hF with h | h
            · exact o7 h
            · exact h : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
      obtain ⟨g1, g2, g3, -⟩ := o8 ep hep
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_full (l' := l') (nm' := nm') (m := m)
        (t := t) (optRtt := optRtt) (optUrg := optUrg) hmatch0 hft hestL rfl hack hnew hF hfa
        (by rw [hxuna]; exact hgt) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2])
        (TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_finish (m := m)
          (rs := headEs t optRtt optUrg ++ [Entry.congestion t ⟨x'.congestion.cwnd.val,
            x'.congestion.ssthresh.val, x'.congestion.mss.val⟩]) hep g1 g2 (hsaved hF) g3
          (by rw [hxuna]; exact hgt) hnew env.snd_nxt (by rw [hxuna]; exact hrange.2)
          (by rw [hxuna]; exact huna') env.flight_le (by rw [hxk, hxuna]; exact f8)
          (by rw [hxk, hxuna]; exact f9)
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
            · rw [List.mem_singleton] at he
              exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from
                Or.inr (Or.inr ⟨_, _, he⟩)).neutral)
          (by rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp) rfl)
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre f1 f4 e1 e3 e9 e10 (eX rfl)
    by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
    · -- ECN-Echo: the cut values, then the entry
      obtain ⟨ce, bE, d, frame, -, round, xcong, xcold, xuna, xmax, -, -, tail, branch, -, xfin, -⟩ :=
        TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim env.cong
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF hece_on.1
          (by rw [← hseg.flags]; exact hece_on.2)
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core
          (by rw [xcong]; show ce.mss.val ≤ 65535; rw [frame.mss_kept]; exact env.cong.1)
          (by rw [xcong]) (by rw [xcong]) xuna xmax hadv tail hent.1 (branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id) xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hprevL := TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_proc (l := l)
        (nm := slotRecordId at_ c) (m := m) (t := t) (optRtt := optRtt) (optUrg := optUrg)
        (cv := ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val, x'.congestion.mss.val⟩)
        hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hxuna]; exact hadv)
        (by rw [hxuna]; exact hrange.2) (by rw [hxuna]; exact huna') hfl_lt hk'
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_quiet (l' := l') (nm' := nm') (m := m)
        hmatch0 hft hestL rfl hack hnew hF
        (by rw [hxc, xcong]; exact frame.mss_kept) (by rw [hxc, xcong]) (by rw [hxc, xcong]; exact frame.recover_kept)
        (by rw [hxc, xcong]; intro h; cases h) (by rw [hxc, xcong]; exact frame.ssthresh_le)
        (Or.inr (by rw [hxc, xcong]; exact frame.cwnd_le)) (by rw [hxc, xcong]; exact round)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2]) hprevL
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt hntw
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre (by rw [xcong]) (by rw [xcong])
        e1 e3 e9 e10 (eX rfl)
    · -- the ACK check's own values (`open_ack` or CUBIC's new ACK), then the entry
      have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
        cases he : c.agreed.ecn with
        | Off => exact Or.inl rfl
        | On =>
          cases hf : x.seg.header.flags.ece with
          | false => exact Or.inr rfl
          | true => exact absurd ⟨he, hf⟩ hece_on
      obtain ⟨_, _, r, cg, bE, d, step, xcong, xcold, -, xuna, xmax, -, -, tail, branch, -, -, -, -, xfin⟩ :=
        TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim env.cong.1
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold
      have shape : cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 ∧ cg.mss = c.congestion.mss := by
        rcases step with hopen | ⟨-, hshape⟩
        · obtain ⟨heq, -, -, -, -⟩ := TcpLayerTopDataGeneralGoAdvCong.open_ack_hyAcked_step hopen
          refine ⟨by rw [heq], by rw [heq], by rw [heq]⟩
        · have hs := hshape.of_hyAcked
          exact ⟨by rw [hs.1], by rw [hs.1], by rw [hs.1]⟩
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [xcong, shape.2.2]; exact env.cong.1)
          (by rw [xcong]; exact shape.1) (by rw [xcong]; exact shape.2.1) xuna xmax hadv tail hent.1
          (branch.imp (fun h => h.1) id) xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_open_cc (l' := l') (nm' := nm') (m := m)
        (t := t) (optRtt := optRtt) (optUrg := optUrg)
        hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
        (by rw [hxc, xcong]; exact TcpLayerTopDataGeneralGoAdvCongCc.cc_ack_hyAcked_of step)
        (by rw [hxc, xcong, shape.1]; intro h; cases h)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2]) hk'
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt hntw
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre (by rw [xcong]; exact shape.1)
        (by rw [xcong]; exact shape.2.1) e1 e3 e9 e10 (eX rfl)

/-- **`Fld.cong_sync` on an advancing peer-`<FIN>` ACK at the pinned witnesses** (`pinCong`,
`pinCwndRed`, `pinReaction`): with the SACK entry, the entry's reaction after the RTT sample
(`peerFin_est_bare_adv_cong_sync_any`, its second half); without it, the congestion record of the
row's values, and `cwndReduced` after it on the ECN-Echo cut (`cong_sync_snoc_cwndReduced`). -/
theorem peerFin_adv_cong_sync_pinned
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {optRtt : Option Nat} {ceHon : Bool} {samp : Option UInt32}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) (optUrg : Option Nat) :
    let x := openRx c c.now.val bts arv .process ceHon [] samp
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t optRtt optUrg (pinCong c c2 c' ack)
        (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  have hany := peerFin_est_bare_adv_cong_sync_any (l' := l') (nm' := nm') (m := m)
    (t := c.now.val) (optRtt := optRtt) (reduced := pinEntryRed c c2 sg) (bts := bts)
    (ceHon := ceHon) (samp := samp) (q := []) (optUrg := optUrg)
    hR hcs_nm hmatch0 hrec env (open_data_state6 hopen) hiu hseg hsyn hack hgo hlift hadv htk.send
    htk.congestion htk.send_cold htk.agreed htk.ends htk.has_rx_ack_window htk.last_rx_ack_window hft'
  by_cases hent : advEntered c c2 ack
  · obtain ⟨hc, hr, hrs⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.1 hent
    rw [hc hadv, hr, hrs]
    exact hany.2 hent
  · obtain ⟨hc, hr, hrs⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.1 hadv hent
    rw [hc, hr, hrs, burstEs_some_eq]
    cases decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil]
      exact hany.1 hent
    · rw [TcpLayerTopDataProcBurst.optCwnd_true]
      have h := cong_sync_snoc_cwndReduced (l' := l') (nm' := nm') (t := c.now.val) (hany.1 hent)
      rw [List.cons_append] at h
      exact h

end AdvCongAny

/-- **`Fld.cong_sync` of a bare peer `<FIN>` at the pinned witnesses, advancing or not**, in any
open-data state past our SYN, for any receive tail that keeps the ACK check's send and
congestion state: the RTT sample and the arrival's sample are the run's (`rttOf`, `sampOf`, none
on an ACK that does not advance); advancing, `peerFin_adv_cong_sync_pinned`; not advancing,
`peerFin_est_bare_nonAdv_cong_sync`. -/
theorem peerFin_cong_sync_pinned
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) (optUrg : Option Nat) :
    let x := openRx c c.now.val bts arv .process ceHon [] (sampOf (runsLaw laws) c sg.stamps ack tv)
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  by_cases hadv : c.send.una.val < ack.val
  · exact peerFin_adv_cong_sync_pinned (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hR hcs_nm hmatch0 hrec env hopen hiu hseg hsyn hack hgo hlift hadv htk hft'
      optUrg
  · have hsn : sampOf (runsLaw laws) c sg.stamps ack tv = none := by simp [sampOf, hadv]
    have hrn : rttOf (runsLaw laws) c sg.stamps ack tv = none := by simp [rttOf, hadv]
    obtain ⟨hpc, hpr⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
    show Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon []
        (sampOf (runsLaw laws) c sg.stamps ack tv)) m :: (burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val)))
    rw [hsn, hrn, hpc, hpr]
    exact peerFin_est_bare_nonAdv_cong_sync (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hmatch0 hrec env hiu hseg hack hfin hgo htk hlift hadv optUrg

#print axioms peerFin_est_bare_adv_cong_sync_any

#print axioms peerFin_adv_cong_sync_pinned

#print axioms peerFin_cong_sync_pinned

end PerSlice
end TcpLayerTopCloseArrivePeerFinResidual
