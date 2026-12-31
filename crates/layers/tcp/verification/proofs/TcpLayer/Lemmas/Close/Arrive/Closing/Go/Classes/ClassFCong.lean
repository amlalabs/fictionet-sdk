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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClasses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- `cong_sync` of the processed row after an ACK of nothing new (SEG.ACK ≤ SND.UNA), both the
row and the ACK check's row outside fast recovery, with the reaction `rq` after the receive:
none with cwnd and ssthresh kept, or one congestion record of the row's values (and
`cwndReduced`) with cwnd and ssthresh at most the old ones (`hqcw`) and no fast retransmit on
the log (`hlatch`). The ACK check keeps the recovery state (a SACK entry or a first duplicate
would put `c2` in fast recovery, `close_go_third_fast`), the round's send
count up to a SACK reset (`TcpLayerTopDataGeneralGoReactCong.same_ack_congestion`, its last
conjunct), the duplicate count by `isDuplicateAck` (`same_ack_dup_iff` without a `<FIN>`; a
`<FIN>` is no duplicate on either side); the receive tail keeps the ACK check's row
(`close_tail_any`). The log side is
`TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_quiet`. -/
theorem nonadv_cong_rq (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (rq : List (Entry Msg))
    (hrq : (rq = [] ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh) ∨
      ∃ t reduced, rq = Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t)
    (hlatch : rq ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received X m]) = true →
      c.congestion.recovery = .Fast)
    (hqcw : c.congestion.recovery ≠ .Fast →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false rq) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false rq) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hrfin := ctx_recv_fin H
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, quietRound⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  have hkept : c2.congestion.recovery = c.congestion.recovery :=
    nonadv_recovery_kept H hiu hle hnf2
  -- the ACK check's row: SND.UNA, SND.MAX, the agreement, the ends, the window heard
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack1, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [H.lift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [hnadv, ↓reduceIte] at una2
  -- the duplicate count and the recovery point (`same_ack_quiet_cong`), round_end and the cold
  -- send fields (`same_ack_round_cold`)
  obtain ⟨cg, hframe, -, hdupq, hnodup, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_quiet_cong
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_round_cold
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  have fmss' := hframe'.mss_kept
  have frec' := hframe'.recover_kept
  have frecov' := hframe'.recovery_kept
  have fdup' := hframe'.duplicate_acks_kept
  -- the arrival's SEG.ACK against SND.UNA on the wire
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; rfl]
    exact Nat.le_trans H.env.iss_lo H.env.iss_le_una
  have hlt62 : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact hlim
  obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt62)
  rw [H.lift] at lifted'
  obtain rfl := TcpLayerArrive.ok_inj lifted'
  have hb32 : sg.ack.val < 4294967296 := sg.ack.hBounds
  have hwire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una := by
    have wire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔
        sg.ack.val = c.send.una.val % 4294967296 := by
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb32]
    rw [wire, ← TcpLayerAcceptable.at_next _ _ hge hb32, ← value]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  -- RFC 5681's duplicate ACK against the native duplicate test
  let duplicateTest := sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
    c.last_rx_ack_window = sg.window
  have hiff : isDuplicateAck inc.agreed inc.proto X = true ↔ ack = c.send.una ∧ duplicateTest := by
    cases hfinb : arv.segment.header.flags.fin
    · have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have synced : (sndState inc.agreed inc.proto).synAcked = true := by
        rw [hss0.2.2.2.1]; exact decide_eq_true hiu
      constructor
      · intro dup
        have test := dup
        rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ rfl H.ackf iss synced H.syn hfinb]
          at test
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        have hak := test.1.2.trans H.env.snd_una
        have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn hak
        exact ⟨hwire.mp hak, iff.mp dup⟩
      · rintro ⟨positionEq, tests⟩
        exact (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn (hwire.mpr positionEq)).mpr tests
    · have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        have h1 := TcpLayerArrive.has_fin sg.flags
        rw [TcpLayerHas.has_eq] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfinb)
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_isDuplicateAck_false inc.agreed inc.proto X
        hfinb]
      constructor
      · intro h0; cases h0
      · rintro ⟨-, t⟩
        exact Bool.noConfusion (hfin_u8.symm.trans t.2.1)
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto X then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : ack = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        exact hquiet positionEq tests.1 tests.2.1 tests.2.2.1 ⟨tests.2.2.2.1, tests.2.2.2.2,
          by rw [← frecov]; exact g1, by rw [← fdup]; exact g2, by rw [← frec]; exact g3⟩
      obtain ⟨heq, hd, -, -⟩ := hdupq positionEq hiu tests hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨positionEq, tests⟩))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · have heq := (hnodup (fun ack0 _ tests => hA ⟨ack0, tests⟩)).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [heq, fdup]
  have cold : c2.congestion.round_end = cg'.round_end ∧
      TcpLayerTopDataGeneralGoSameAckCong.ColdKeep c c2 := by
    by_cases duplicate : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val
    · exact hq1 duplicate (fun hhas hlast hg =>
        hquiet duplicate.1 duplicate.2.1 duplicate.2.2.1 duplicate.2.2.2 ⟨hhas, hlast,
          by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
          by rw [← frec']; exact hg.2.2⟩)
    · exact hq2 duplicate
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by rw [cold.1]; exact hround'
  -- the round's send count: kept, or reset by the SACK blocks with SACK agreed
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    obtain ⟨hpeerOn, hourOn⟩ := H.match0.agreed_sack_sync hft hnss hntw
    have hsynsNe : ourSyns inc.proto ≠ [] := by
      intro hnil
      have hnone :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      have hiss1 := hss0.1
      rw [hnone] at hiss1; cases hiss1
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    rw [vcold]
    rcases quietRound.1 hnf hkept with same | ⟨reset, on⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn on)⟩
  -- the log: SND.UNA kept
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.trans cold.2
    (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq vcold)
  refine TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_quiet (ur := []) (rq := rq)
    H.match0 hft hestL rfl H.ackf hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ roundSent (by rw [vhas, has2]) ?_ (Or.inl rfl) hrq hlatch hqcw hntw
  rw [vlast, last2]
  change sg.window.val = arv.segment.header.window.toNat
  rw [hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

/-- `nonadv_cong_rq` with no reaction: outside fast recovery without an ECN-Echo cut the ACK
check keeps cwnd and ssthresh (`same_ack_no_eceCut_not_fast_cong_eq`). -/
theorem nonadv_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (hnc : ¬ eceCut c sg) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  obtain ⟨hcw2, hss2⟩ :=
    TcpLayerTopDataArriveQuietResidual.same_ack_no_eceCut_not_fast_cong_eq (runsLaw laws)
      H.env.sacked hlim H.env.cong hopen H.go H.lift hle hnc
      (fun ha hf0 first => hquiet ha first.1 hf0 first.2.1 first.2.2.1)
      (nonadv_recovery_kept H hiu hle hnf2) hnf
  exact nonadv_cong_rq H hiu hle hnf hnf2 []
    (Or.inl ⟨rfl, by rw [vcong]; exact hcw2, by rw [vcong]; exact hss2⟩) (fun h => absurd rfl h)
    (fun _ => ⟨Nat.le_of_eq (by rw [vcong, hcw2]), Nat.le_of_eq (by rw [vcong, hss2])⟩)

/-- `cong_sync` of the processed row, class E. -/
theorem classE_cong (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) :=
  nonadv_cong H hE.1 (Nat.le_of_eq hE.2.2.2.2) hE.2.1 hE.2.2.1 hE.2.2.2.1

/-- `cong_sync` of the processed row, class F. -/
theorem classF_cong (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) :=
  nonadv_cong H hF.1 (Nat.le_of_lt hF.2.2.2.2) hF.2.1 hF.2.2.1 hF.2.2.2.1

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **The loss reaction of the third duplicate ACK meets the endpoint rules** (RFC 5681
section 3.2, on a CLOSING or LAST-ACK row): after the receive, the log with
`lossSuffix c c2 now (ecnOn c)` appended still meets the endpoint rules and owes nothing
pending. The duplicate stage of the ACK check (`close_go_stage`: the row `before` after the SACK
and ECE steps, its `AckDuplicateOutcome`) gives the trigger and the record
(`TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss`); the arrival leaves our FIN
unacknowledged (`state_sync`, SND.UNA kept), so the log is in neither LAST-ACK with our FIN
acknowledged nor TIME-WAIT. As `go_slice_third_duplicate_step` on ESTABLISHED. -/
theorem classE3_third_step (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) none none false)
      (lossSuffix c c2 c.now.val (ecnOn c)) := by
  obtain ⟨hiu, hnf, -, -⟩ := hE3
  have hak := ack_wire_una H hT.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hfinS : arv.segment.header.flags.fin = false := fin_flag_false hseg hT.2.2.1
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  change ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
    (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)))
    (lossSuffix c c2 (X).t (ecnOn c))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  -- the duplicate stage of the ACK check
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have e1 : ack = ack1 := TcpLayerArrive.ok_inj (H.lift.symm.trans hl1)
  rw [← e1] at hdup
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2, -, hba, hbs, hframe⟩ := hdup hnadv
  have hdupT : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [bu, bm]; exact hfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hak0.trans bu.symm, ht⟩, by simp [hfinB]⟩, hf⟩, ?_⟩
    rw [bi, bu]
    exact hiu
  -- the log
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hact : (X).d.action = .process := rfl
  have hproj : proj (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n))) = inc.proto ++ [.received X] := by
    rw [show entries inc.log ++ Entry.received X m ::
        TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
          (fun n => Entry.report (X).t (.urgent n)) =
        (entries inc.log ++ [Entry.received X m]) ++
          TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
            (fun n => Entry.report (X).t (.urgent n)) by simp,
      TcpProtoSpec.SendStream.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj,
      List.append_nil, TcpProtoSpec.SendStream.proj_append]
    rfl
  have hended : ended (inc.proto ++ [.received X]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, H.match0.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received X]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received X]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  -- our FIN stays unacknowledged: SND.UNA is kept
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una :=
    TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq
        (show (X).seg.header.ack = (sndState inc.agreed inc.proto).una from
          hak.trans H.env.snd_una.symm))
  have hofa0 : ourFinAcked inc.agreed inc.proto = false := by
    have h := (H.match0.state_sync hft).2.2.2
    rcases H.st with h0 | h0 | h0 <;> rw [h0] at h <;> exact h
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false := by
    unfold ourFinAcked at hofa0 ⊢
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hun]
    exact hofa0
  have htw : timeWait inc.agreed (inc.proto ++ [.received X]) = false := by
    unfold timeWait
    rw [hofa]
    simp
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
    have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
        (fun n => Entry.report (X).t (.urgent n)), y.time ≤ (X).t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · simp [TcpLayerTopDataProcBurst.optEntry] at hy
  have hempty_x : (X).seg.data.isEmpty = true := by
    have h := hseg.text
    rw [ht] at h
    simp only [List.isEmpty_iff]
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwindow : (X).seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
    show arv.segment.header.window = _
    rw [hseg.window]
    exact congrArg (fun w : U16 => UInt16.ofNat w.val) hgd.2.1.symm
  -- the old record's recovery facts
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc :=
    H.recs
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  have hnewreno := hrb.newreno (Nat.lt_trans hiu hfl)
  obtain ⟨_, -, -, _, hdup_eq, hfast_iff, -⟩ := H.match0.cong_sync hft hestL
  have hno_ep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some p =>
      exfalso
      exact hnf (hfast_iff.mpr (Or.inr (by simp [hep])))
  have hdup2v : c.congestion.duplicate_acks.val = 2 := hgd.2.2.2.1
  have hdup_lt3 : dupAcks inc.agreed (entries inc.log) < 3 := by
    have hd := hdup_eq (by omega)
    omega
  have hlimited := hrb.limited hestL hno_ep hdup_lt3
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
  have hls : lossSuffix c c2 (X).t (ecnOn c) = lossSuffix c r (X).t (ecnOn c) := by
    unfold lossSuffix; rw [hc2]
  rw [hls]
  intro offer handed _cookie htr hnp
  exact TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss (config.receive_bytes (slotRecordId at_ c)) key net
    (bufLaw laws) (runsLaw laws) (x := X) (seg := sg) (ack := ack) (m := m) (optUrg := none)
    (reduced := ecnOn c) H.env H.match0 hft hestL hact H.ackf H.syn hfinS hempty_x hak hgd.1
    hwindow bu bm hbs hba hframe hdupT (hg.mpr hgd) hout hnewreno hlimited hsmssCap htr hnp
    htime' (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait)
    (by rw [hproj]; exact habort) (by rw [hproj]; exact fun _ => hofa) (by rw [hproj]; exact htw)

#print axioms classE3_third_step

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`cong_sync` of the processed row after the third duplicate ACK** (CLOSING or LAST-ACK):
the record's new log ends with `lossSuffix`. The ACK check's walk on the same ACK
(`same_ack_walk`, `duplicate_first_cold`) gives fast recovery at SND.MAX - 1, three duplicate
ACKs, the loss flight, no segment of the episode sent, the round and the previous loss window,
and the episode's budget; the receive tail keeps the ACK check's congestion and cold send state
(`close_tail_any`). The log side is `same_ack_cong_sync_third`. As
`same_ack_cong_sync_slice_third` and `same_ack_third_budget` on ESTABLISHED. -/
theorem classE3_third_cong (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  obtain ⟨hiu, hnf, -, -⟩ := hE3
  have hak := ack_wire_una H hT.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hfinS : arv.segment.header.flags.fin = false := fin_flag_false hseg hT.2.2.1
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- the ACK check's row
  have hlift : seq.lift_seq c.send.una sg.ack = ok c.send.una := by
    have h := H.lift; rw [hak0] at h; exact h
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded flight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  have hack' : c.send.una = ack' := TcpLayerArrive.ok_inj liftAck
  rw [← hack'] at inside
  have inRangeFacts := inside (TcpEffect.AckInside.of_una_le hiu (le_refl _) H.env.una_le_max)
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- the duplicate stage: fast recovery entered at SND.MAX - 1 with the loss flight
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have e1 : ack = ack1 := TcpLayerArrive.ok_inj (H.lift.symm.trans hl1)
  rw [← e1] at hdup
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2r, hc2rc, -, -, hframeB⟩ := hdup hnadv
  have hdupT : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [bu, bm]; exact hfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hak0.trans bu.symm, ht⟩, by simp [hfinB]⟩, hf⟩, ?_⟩
    rw [bi, bu]
    exact hiu
  obtain ⟨-, -, -, hfirst, -⟩ := hout
  obtain ⟨-, -, -, hlf, hrecovery, hrecover, hmssB, -⟩ := hfirst hdupT (hg.mpr hgd)
  -- the walk: three duplicate ACKs, the round, the episode's sends and budget
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, hround2, hcold2, huna2, hmax2, hkeep2, hhas2,
    hlast2, stage, hentry4, hc2cold, hc2cong⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_walk (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go hlift
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨d1, d2, d3, d5, d6, d7, d8, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold (by rw [fmss]; exact H.env.cong.1)
      ⟨ht, bne_eq_false_iff_eq.mp hfinB, hhas2.trans gh, hlast2.trans gl⟩ hguard2 
      (stage.run_of_plain ⟨rfl, hfl, hiu⟩ ht (bne_eq_false_iff_eq.mp hfinB))
  -- the log
  have hack_una : (X).seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans H.env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto X = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hisdup : isDuplicateAck inc.agreed inc.proto X = true :=
    (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) H.env H.match0
      hft hseg hiu rfl H.ackf H.syn hak).mpr ⟨ht, hfinB, hfl, gh, gl⟩
  obtain ⟨dups4, mask4, h43⟩ : ∃ dups mask, self4 = { self3 with
      incarnation := { self3.incarnation with
        cold_mask := mask,
        send_cold := { self3.send_cold with sack_dups := dups } } } := by
    rcases hentry4 with h | ⟨row1, dup, hsec⟩
    · exact h
    · obtain ⟨_, _, hrow1⟩ := dup.exists_shape
      have hne := hsec.1
      rw [hrow1] at hne
      change self3.congestion.recovery = .None at hne
      rw [d7] at hne; cases hne
  have hc'cong : c'.congestion = self3.congestion := by rw [vcong, hc2cong.1, h43]
  have hc'cold : c'.send_cold = { self3.send_cold with sack_dups := dups4 } := by rw [vcold, hc2cold, h43]
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc :=
    H.recs
  -- the episode's budget against the log's outstanding segments
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received X m]) / 2) 1 := by
    refine TcpLayerTopDataArriveQuietResidual.third_budget_of_gt_one (fun hgt => ?_)
    rw [hc'cold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := d8 hgt
    obtain ⟨kiss, kfin, kL⟩ := hkeep2
    rw [kL] at hpos hb
    rw [huna2, hmax2, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr kiss,
      TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr kfin] at hb
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt H.match0 hft
        (Nat.lt_of_lt_of_le hiu H.env.una_le_max)).1, Option.isSome_some]
    have hcov := TcpLayerTopDataArriveQuietResidual.flight_le_outstandingSegments
      (tr := entries inc.log) (u := c.send.una)
      hrec.records.1.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome H.env.snd_una H.env.snd_nxt
      le_rfl (by have := H.env.flight_le; omega) H.env.iss_le_una
    rw [TcpLayerTopDataArriveQuietResidual.outstandingSegments_snoc_received_at_una inc.agreed
      (entries inc.log) X m hack_una]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  have hls : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' (X).t (ecnOn c) := by
    rw [show (X).t = c.now.val from rfl]
    unfold lossSuffix
    rw [vcong]
  show Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: ([] ++ lossSuffix c c2 c.now.val (ecnOn c))))
  rw [hls]
  have hlog := TcpLayerTopDataGeneralGoSameAckCong.third_dup_log_facts H.match0 hft hestL hnew hisdup
    ⟨g1, g2, g3⟩ (m := m)
  refine TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_third (ur := [])
    H.env H.match0 hft hestL hiu rfl H.ackf hnew g1 hlog.1
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong, hc2r, hmssB]; exact hframeB.1) (by rw [vcong, hc2r]; exact hrecovery)
    (by rw [vcong, hc2r, hrecover, bm])
    (TcpLayerTopDataGeneralGoSameAckCong.dup_sync_of_eq (by rw [hc'cong, ← hlog.2]; exact d1))
    (by rw [hc'cong, d2]; exact hround2)
    (by rw [vcold, hc2rc, hlf, bm, bu])
    (by rw [hc'cold]; exact d3)
    (by rw [hc'cold, d5]; exact hcold2.1) (by rw [hc'cold, d6]; exact hcold2.2.1)
    (by rw [vhas, has2]) ?_ hbudget hak (Or.inl rfl)
  show c'.last_rx_ack_window.val = arv.segment.header.window.toNat
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms classE3_third_cong
/-! ### `ProcOut` from `Out` -/

/-- **`ProcOut` of the processed row from `Out`** at any witnesses
(`TcpLayerTopCloseArriveClosingGoStep.close_go_procOut_of_parts`; the row's `ShiftOff` and the
peer's FIN of a CLOSE-WAIT row from its `RowReads`). -/
theorem procOut_of_out (H : CTX) {optCong : Option CongestionVars}
    {emit : Bool} {rr : List (Entry Msg)} (hout : OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) :
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  obtain ⟨hrs, hstep, hreact, hok, est, hloss⟩ := hout
  exact TcpLayerTopCloseArriveClosingGoStep.close_go_procOut_of_parts H.rel H.reads H.rows
    H.recs.records.2.1.shift_off H.slot H.st (fun _ => ctx_recv_fin H) H.cs_nm H.match0 H.env H.now_eq
    H.recv H.dec H.seg_of H.bts_eq H.rep H.disc H.net_eq H.loc H.dst H.src H.ret H.v1 H.v2 H.rst
    H.syn H.ackf H.ingress H.act H.go H.run H.lift H.tsval _ optCong emit rr rfl hrs hloss hstep hreact
    hok est

end Classes
end TcpLayerTopCloseArriveClosingGoClasses
