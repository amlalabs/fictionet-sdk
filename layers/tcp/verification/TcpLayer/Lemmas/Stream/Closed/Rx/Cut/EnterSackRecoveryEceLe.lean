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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ClearLimitedTransmit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedRxCut

open TcpLayerTopStreamClosedRxCutBase (cutCwnd handle_ece_cut_cong)

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopCloseArriveUnaSpec (PrevLossCap isCubic)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The ECN-Echo cut carried through the ACK check (`TcpLayerTopStreamClosedRxCut`)

RFC 3168 section 6.1.2: an ECN-Echo that cuts (`handle_ece`, `eceCut`) sets cwnd and ssthresh
as on a loss. The rest of the native ACK check (`accept_ack`: `duplicate`,
`enter_sack_recovery`) under `ece_block` takes the minimum of its own values with the values
before it, so the arrival's congestion record stays within the cut's bound
(`StreamClosed`'s `ecn` closure, `RxClosed`):

* `enter_sack_recovery_ece_le`: the SACK entry under ECN-Echo raises neither cwnd nor ssthresh
  and keeps SMSS;
* `same_ack_cut_cong`: the ACK check after a same-ACK cut leaves cwnd and ssthresh within the
  cut (`TcpLayerTopStreamClosedRxCutBase.handle_ece_cut_cong`);
* `rxClosed_cut_of_cong`, `sc_rx_lossSuffix_cut`, `sc_same_ack_cut`: the arrival's `RxClosed`
  and `StreamClosed` from the cut's record.
-/

/-- `cap_successive_loss` keeps SMSS and does not raise ssthresh. -/
theorem cap_successive_loss_le {x d : conn.Conn B E} {una cw th : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cw th = ok d) :
    d.congestion.mss = x.congestion.mss ∧
      d.congestion.ssthresh.val ≤ x.congestion.ssthresh.val := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, le_rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨s2, s2Run, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    refine ⟨rfl, ?_⟩
    change s2.val ≤ _
    rw [TcpEffect.min64_val s2Run]; exact Nat.min_le_left _ _

#print axioms cap_successive_loss_le

/-- `cap_successive_loss` with the cwnd `cw` before the step: SMSS kept, ssthresh not raised,
and cwnd at most the row's, or at most max(`cw`, SMSS) (Reno max(cw / 2, SMSS), CUBIC
cw - 1 or cw). -/
theorem cap_successive_loss_cwnd {x d : conn.Conn B E} {una cw th : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cw th = ok d) :
    d.congestion.cwnd.val ≤ max x.congestion.cwnd.val (max cw.val x.congestion.mss.val) := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact Nat.le_max_left _ _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨alg, w⟩, wRun, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s3, s3Run, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    change s3.val ≤ _
    rw [TcpEffect.min64_val s3Run]
    refine (Nat.min_le_right _ _).trans ((?_ : w.val ≤ max cw.val x.congestion.mss.val).trans
      (Nat.le_max_right _ _))
    cases algorithm : x.settings.algorithm <;> rw [algorithm] at wRun
    · obtain ⟨q, qRun, wRun⟩ := bind_ok_inv wRun
      obtain ⟨m, mRun, wRun⟩ := bind_ok_inv wRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
      rw [TcpEffect.max64_val mRun]
      obtain ⟨q', qRun', qVal'⟩ := UScalar.div_spec (x := cw) (y := 2#u64) (by decide)
      rw [qRun'] at qRun
      obtain rfl := ok_inj qRun
      rw [qVal']
      exact max_le_max (Nat.div_le_self _ _) le_rfl
    · obtain ⟨dd, dRun, wRun⟩ := bind_ok_inv wRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
      split at dRun
      · rename_i big
        have bigv : cw.val > x.incarnation.congestion.mss.val := big
        obtain ⟨d', dRun', dVal'⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.sub_spec
          (x := cw) (y := 1#u64) (by change 1 ≤ cw.val; omega))
        rw [dRun'] at dRun
        rw [← ok_inj dRun, dVal'.1]
        exact (Nat.sub_le _ _).trans (Nat.le_max_left _ _)
      · rw [← ok_inj dRun]; exact Nat.le_max_left _ _

#print axioms cap_successive_loss_cwnd

/-- **`enter_sack_recovery` under ECN-Echo raises neither cwnd nor ssthresh** and keeps SMSS
(`arrive.rs`: ssthresh := min(ssthresh, old ssthresh), cwnd := min(cwnd, old cwnd) after the
successive-loss cap). Read from the translated code. -/
theorem enter_sack_recovery_ece_le {row next : conn.Conn B E} {ended : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row true ended = ok next) :
    next.congestion.mss = row.congestion.mss ∧
      next.congestion.cwnd.val ≤ row.congestion.cwnd.val ∧
      next.congestion.ssthresh.val ≤ row.congestion.ssthresh.val := by
  unfold arrive.Conn.enter_sack_recovery at run
  have kept (h : next = row) :
      next.congestion.mss = row.congestion.mss ∧
      next.congestion.cwnd.val ≤ row.congestion.cwnd.val ∧
      next.congestion.ssthresh.val ≤ row.congestion.ssthresh.val := by
    subst h; exact ⟨rfl, le_rfl, le_rfl⟩
  cases hr : row.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | None =>
  simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
  obtain ⟨prev, prevRun, -⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
  rw [prevRun, bind_ok] at run
  by_cases reached : prev < row.incarnation.congestion.recover
  · simp only [reached, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [reached, ↓reduceIte] at run
  by_cases empty : row.incarnation.send.una >= row.incarnation.send.max
  · simp only [empty, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [empty, ↓reduceIte] at run
  obtain ⟨edge, edgeRun, run⟩ := bind_ok_inv run
  by_cases atEdge : edge ≤ row.incarnation.send.una
  · simp only [atEdge, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [atEdge, ↓reduceIte] at run
  obtain ⟨exitRec, -, run⟩ := bind_ok_inv run
  obtain ⟨flight, flightRun, run⟩ := bind_ok_inv run
  obtain ⟨dataFlight, dataRun, run⟩ := bind_ok_inv run
  obtain ⟨⟨cg, cc⟩, startRun, run⟩ := bind_ok_inv run
  obtain ⟨capped, thresholdRun, run⟩ := bind_ok_inv run
  obtain ⟨self1, capRun, run⟩ := bind_ok_inv run
  obtain ⟨self2, eceRun, run⟩ := bind_ok_inv run
  obtain ⟨self3, clearRun, run⟩ := bind_ok_inv run
  obtain ⟨rec, recRun, run⟩ := bind_ok_inv run
  obtain ⟨self4, budgetRun, finalRun⟩ := bind_ok_inv run
  have startMss : cg.mss = row.congestion.mss := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨threshold, thRun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec dataFlight
          row.incarnation.congestion.mss hmss
      rw [thRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      rfl
    · obtain ⟨cg', cb', lossRun, lossMss, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_on_loss_total_spec
          { row.incarnation.congestion with recovery := congestion.Recovery.None }
          row.incarnation.cc.cubic dataFlight hmss
      rw [lossRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      exact lossMss
  obtain ⟨t, tRun, thresholdRun⟩ := bind_ok_inv thresholdRun
  obtain rfl := (ok_inj thresholdRun).symm
  have tle : t.val ≤ row.congestion.ssthresh.val := by
    rw [TcpEffect.min64_val tRun]; exact Nat.min_le_right _ _
  obtain ⟨c1mss, c1ss⟩ := cap_successive_loss_le capRun
  obtain ⟨cw, cwRun, eceRun⟩ := bind_ok_inv eceRun
  obtain rfl := (ok_inj eceRun).symm
  have cwle : cw.val ≤ row.congestion.cwnd.val := by
    rw [TcpEffect.min64_val cwRun]; exact Nat.min_le_right _ _
  have clearCong : self3.congestion = { self1.congestion with cwnd := cw } := by
    rewrite [conn.Conn.clear_limited_transmit_eq] at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun]
  obtain ⟨budget, budgetShape⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM
    { self3 with
      incarnation.congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast, recover := rec },
      incarnation.send_cold := { self3.incarnation.send_cold with
        loss_flight := flight, sack_resent := 0#u64 } }
    flight row.incarnation.send.una row.incarnation.send.max
  rw [budgetShape] at budgetRun
  have e4 := ok_inj budgetRun
  replace finalRun := (TcpLayerArrive.sack_entry_refresh iR iM eR eM self4 row.incarnation.send.max row.incarnation.send.una).symm.trans finalRun
  obtain ⟨mask, maskRun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { self4 with
      incarnation.resend := conn.Resend.First,
      incarnation.ecn := TcpLayerArrive.sackEntryEcn self4.incarnation.agreed.ecn
        self4.incarnation.ecn row.incarnation.send.max,
      incarnation.send_cold := { self4.incarnation.send_cold with rxt := row.incarnation.send.una } }
  rw [maskRun] at finalRun
  obtain rfl := (ok_inj finalRun).symm
  subst e4
  change self3.congestion.mss = _ ∧ self3.congestion.cwnd.val ≤ _ ∧ self3.congestion.ssthresh.val ≤ _
  rw [clearCong]
  refine ⟨c1mss.trans startMss, cwle, c1ss.trans tle⟩

#print axioms enter_sack_recovery_ece_le

section Row

open TcpLayerTopInv
open TcpLayerTopStreamClosed (RxClosed)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {rR : core.convert.AsRef Rn (Slice assemble.Run)} {rM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwR : PoolProofs.Lawful rR rM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-! ## The arrival's `RxClosed` from the cut's record -/

/-- FlightSize (RFC 5681 section 2) of the protocol log is SND.MAX - SND.UNA of the row, past
our SYN (`TcpLayerTopTimersTickRtoOk.flightSize_of_row` with nothing outstanding allowed). -/
theorem flightSize_of_row_le (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val < row.send.una.val) (hle : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826) :
    flightSize inc.agreed inc.proto = row.send.max.val - row.send.una.val := by
  obtain ⟨h1, h2, h3, _⟩ := hm.snd_sync hft (by omega)
  unfold flightSize
  dsimp only
  rw [h1, h2, h3]
  simp only [Option.isSome_some, ↓reduceIte, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

#print axioms flightSize_of_row_le

/-- **An arrival that cuts closes its own closures** when its reaction carries a congestion
record within the cut (`cutCwnd`, the loss threshold of the flight, the row's SMSS) and a
`.cwndReduced`: the row's congestion state is the last record (`cong_sync`), its controller the
log's (`settings_sync`) and its flight FlightSize (`flightSize_of_row`). -/
theorem rxClosed_cut_of_cong (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hest : established inc.agreed inc.proto = true)
    (hiss : row.send.iss.val < row.send.una.val) (hle : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    {x : Rx} {m : RecvMore} (es : List (Entry Msg)) {k t : Nat} {cv : CongestionVars}
    (hk : es[k]? = some (.congestion t cv)) (hmss : cv.smss = row.congestion.mss.val)
    (hcw : cv.cwnd ≤ cutCwnd row.settings.algorithm row.congestion.cwnd.val
      (row.send.max.val - row.send.una.val) row.congestion.mss.val)
    (hss : cv.ssthresh ≤ lossThresholdFor (isCubic row.settings.algorithm)
      (row.send.max.val - row.send.una.val) row.congestion.mss.val)
    (hcwr : ∃ (k' t' : Nat), es[k']? = some (.wire (.cwndReduced t'))) :
    RxClosed inc.agreed (entries inc.log) (.received x m :: es) 0 (.received x m) := by
  obtain ⟨⟨pc0, hpc0, hcw0, -, -⟩, -⟩ := hm.cong_sync hft hest
  have hfl := flightSize_of_row_le hm hft hiss hle hdiff
  have hcub := hm.settings_sync.2.1
  refine TcpLayerTopStreamClosedRx.rxClosed_cut hm hft hest es
    (fun pc hpc => ⟨k, t, cv, hk, ?_, ?_⟩) (fun _ _ _ _ => hcwr)
  · rw [hpc0] at hpc
    obtain rfl := Option.some.inj hpc
    rw [hcub, hfl, hmss, hcw0]
    unfold cutCwnd at hcw
    cases halg : row.settings.algorithm <;> rw [halg] at hcw <;> simpa [isCubic] using hcw
  · rw [hcub, hfl, hmss]
    cases halg : row.settings.algorithm <;> rw [halg] at hss <;> simpa [isCubic] using hss

#print axioms rxClosed_cut_of_cong

/-- **A same-ACK loss reaction after a cut keeps `StreamClosed`**: the arrival closes its own
closures (`rxClosed_cut_of_cong`: the record `lossSuffix` carries within the cut, then
`.cwndReduced`, ECN being on) and its reaction's record is followed by `.cwndReduced`
(`sc_rx_lossSuffix`). -/
theorem sc_rx_lossSuffix_cut (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hest : established inc.agreed inc.proto = true)
    (hiss : row.send.iss.val < row.send.una.val) (hle : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    {c' : conn.Conn Bf Rn} (hon : ecnOn row = true)
    {x : Rx} {m : RecvMore} {t : Nat} (u : Option Nat)
    (hmss : c'.congestion.mss = row.congestion.mss)
    (hcw : c'.congestion.cwnd.val ≤ cutCwnd row.settings.algorithm row.congestion.cwnd.val
      (row.send.max.val - row.send.una.val) row.congestion.mss.val)
    (hss : c'.congestion.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
      (row.send.max.val - row.send.una.val) row.congestion.mss.val) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix row c' t (ecnOn row))) := by
  refine TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hm hft hne rfl u ?_
  rw [hon]
  cases u
  · exact rxClosed_cut_of_cong hm hft hest hiss hle hdiff _ (k := 1) (t := t)
      (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (by simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd])
      (by rw [hmss]) hcw hss
      ⟨2, t, by simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd]⟩
  · exact rxClosed_cut_of_cong hm hft hest hiss hle hdiff _ (k := 2) (t := t)
      (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (by simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd])
      (by rw [hmss]) hcw hss
      ⟨3, t, by simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd]⟩

#print axioms sc_rx_lossSuffix_cut

/-- **A same-ACK cut's quiet reaction keeps `StreamClosed`**: the reaction is the optional urgent
report, the congestion record within the cut, then `.cwndReduced` (`quietReaction` when the cut
moves `reduced_until`); the arrival closes its own closures (`rxClosed_cut_of_cong`) and the
record its `cwndCong` trigger (the `.cwndReduced` after it). -/
theorem sc_rx_pair_cut (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hest : established inc.agreed inc.proto = true)
    (hiss : row.send.iss.val < row.send.una.val) (hle : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    {c' : conn.Conn Bf Rn} {x : Rx} {m : RecvMore} {t1 t2 : Nat} (u : Option Nat)
    (hmss : c'.congestion.mss = row.congestion.mss)
    (hcw : c'.congestion.cwnd.val ≤ cutCwnd row.settings.algorithm row.congestion.cwnd.val
      (row.send.max.val - row.send.una.val) row.congestion.mss.val)
    (hss : c'.congestion.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
      (row.send.max.val - row.send.una.val) row.congestion.mss.val) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t1 (.urgent n)) ++
        [Entry.congestion t2
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
         Entry.wire (.cwndReduced t2)])) := by
  set k := (optEntry u (fun n => Entry.report (Message := Msg) t1 (.urgent n))).length with hk
  have hlen : k ≤ 1 := by rw [hk]; cases u <;> simp [optEntry]
  have hget : ∀ j, (optEntry u (fun n => Entry.report (Message := Msg) t1 (.urgent n)) ++
      [Entry.congestion t2
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
       Entry.wire (.cwndReduced t2)])[j]? =
      if j < k then (optEntry u (fun n => Entry.report (Message := Msg) t1 (.urgent n)))[j]?
      else if j = k then some (Entry.congestion t2
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      else if j = k + 1 then some (Entry.wire (.cwndReduced t2)) else none := by
    intro j
    split
    · rename_i hj; rw [List.getElem?_append_left hj]
    · rename_i hj
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj)]
      split
      · rename_i e; subst e; rw [← hk, Nat.sub_self]; rfl
      · split
        · rename_i _ e; subst e; rw [← hk, show k + 1 - k = 1 by omega]; rfl
        · rename_i e1 e2
          rw [← hk]
          apply List.getElem?_eq_none
          simp only [List.length_cons, List.length_nil]
          omega
  refine hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hne)
    (rxClosed_cut_of_cong hm hft hest hiss hle hdiff _ (k := k) (t := t2)
      (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (by rw [hget]; simp) (by show c'.congestion.mss.val = _; rw [hmss]) hcw hss
      ⟨k + 1, t2, by rw [hget]; simp⟩) ?_
  intro j e hj
  rw [hget] at hj
  split at hj
  · left
    rename_i hjk
    have hmem := List.mem_of_getElem? hj
    cases u <;> simp [optEntry] at hmem
    subst hmem; trivial
  · split at hj
    · rename_i e0
      obtain rfl := Option.some.inj hj
      right
      exact TcpLayerTopStreamClosedRx.congClosed_of_cwndReduced (k := k + 1 + 1) (t' := t2)
        (by omega) (by rw [List.getElem?_cons_succ, hget]; simp [e0])
    · split at hj
      · obtain rfl := Option.some.inj hj
        left; trivial
      · cases hj

#print axioms sc_rx_pair_cut

/-- A record after an arrival on a SACK connection in fast recovery or a loss episode, with
only non-congestion reaction entries between, is recovery deflation (RFC 6675 section 5 step C:
SACK recovery adjusts cwnd on every ACK in loss recovery). -/
theorem deflation_of_sack {a : Agreed} {tr pre : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hpre : ∀ e ∈ pre, e.isReaction = true ∧ e.isCongestion = false)
    (hsack : sackAgreed (proj tr) = true)
    (hrec : inRecovery a tr = true ∨ (lossEpisode a tr).1.isSome = true) :
    isRecoveryDeflation a (tr ++ Entry.received x m :: pre) = true := by
  unfold isRecoveryDeflation
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ pre rfl
    (fun e he => (hpre e he).1)]
  simp only [TcpLayerTopDataProcTail.drop_append_head_react,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length, hsack, Bool.or_true,
    Bool.and_true]
  have hnc : pre.any Entry.isCongestion = false := by
    rw [List.any_eq_false]; intro e he; simp [(hpre e he).2]
  rw [hnc]
  rcases hrec with h | h <;> simp [h]

#print axioms deflation_of_sack

/-- **A same ACK without a cut keeps `StreamClosed`** with its quiet reaction (the optional urgent
report and `quietReaction` without `.cwndReduced`): the arrival closes its own closures (`hrx`),
and the reaction's record, when there is one, is no reduction (cwnd not lowered) or SACK recovery
deflation in fast recovery (`deflation_of_sack`, `RowMatchesInc.sack_agreed_of_repair`). -/
theorem sc_rx_quiet_nocut (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    {c' : conn.Conn Bf Rn} {x : Rx} {m : RecvMore} {t1 t2 : Nat} (u : Option Nat)
    (hrx : RxClosed inc.agreed (entries inc.log)
      (.received x m :: (optEntry u (fun n => Entry.report t1 (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t2 false)) 0 (.received x m))
    (hcase : row.congestion.cwnd.val ≤ c'.congestion.cwnd.val ∨
      (row.congestion.repair = .Sack ∧ row.congestion.recovery = .Fast)) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t1 (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t2 false)) := by
  refine hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hne)
    hrx ?_
  obtain ⟨⟨pc0, hpc0, hcw0, -, -⟩, -, -, -, -, hfastIff, -⟩ := hm.cong_sync hft hest
  set hd := (optEntry u (fun n => Entry.report (Message := Msg) t1 (.urgent n))) with hhd
  have hdq : ∀ e ∈ hd, TcpLayerTopStreamClosed.QuietEntry e ∧ e.isReaction = true ∧
      e.isCongestion = false ∧ (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c) := by
    intro e he
    rw [hhd] at he
    cases u <;> simp [optEntry] at he
    subst he
    exact ⟨trivial, rfl, rfl, by simp, by simp⟩
  -- the record, when there is one, closes its trigger
  have hrecord : ∀ cv : CongestionVars, cv.cwnd = c'.congestion.cwnd.val →
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
        (.received x m :: (hd ++ [Entry.congestion t2 cv])) (hd.length + 1)
        (Entry.congestion t2 cv) := by
    intro cv hcv
    have htake : (entries inc.log ++ Entry.received x m :: (hd ++ [Entry.congestion t2 cv])).take
        ((entries inc.log).length + (hd.length + 1)) = entries inc.log ++ Entry.received x m :: hd := by
      rw [TcpLayerTopStreamClosed.take_len_add]; simp
    have hnow : congestionNow (entries inc.log ++ Entry.received x m :: hd) =
        congestionNow (entries inc.log) := by
      apply TcpLayerTopStreamClosedRx.congestionNow_append_noCong
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨by simp, by simp⟩
      · exact ⟨(hdq e he).2.2.2.1, (hdq e he).2.2.2.2⟩
    refine ⟨t2, cv, rfl, fun pc hpc hcut hdefl _ => ?_⟩
    rw [htake, hnow, hpc0] at hpc
    obtain rfl := Option.some.inj hpc
    rcases hcase with hge | ⟨hsk, hfast⟩
    · omega
    · rw [htake, deflation_of_sack (fun e he => ⟨(hdq e he).2.1, (hdq e he).2.2.1⟩)
        (RowMatchesInc.sack_agreed_of_repair hm hft hsent hne hest hsk)
        (by
          rcases (hfastIff.mp hfast) with h | h
          · exact Or.inl h
          · exact Or.inr h)] at hdefl
      cases hdefl
  intro j e hj
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at hj
  split at hj
  · left
    rw [List.append_nil] at hj
    exact (hdq e (List.mem_of_getElem? hj)).1
  · simp only [TcpLayerTopDataProcBurst.optCwnd, Bool.false_eq_true, ↓reduceIte] at hj
    rcases Nat.lt_trichotomy j hd.length with hlt | heq | hgt
    · rw [List.getElem?_append_left hlt] at hj
      exact Or.inl (hdq e (List.mem_of_getElem? hj)).1
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      right
      have := hrecord ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ rfl
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      split
      · contradiction
      · simpa [TcpLayerTopDataProcBurst.optCwnd] using this
    · rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hj
      obtain ⟨k, hk⟩ : ∃ k, j - hd.length = k + 1 := ⟨j - hd.length - 1, by omega⟩
      rw [hk] at hj
      simp at hj

#print axioms sc_rx_quiet_nocut

/-- **An arrival and its burst after a log with no congestion state** (the ACK of our SYN that
establishes the connection): the arrival meets no congestion state, nor does the burst's
first congestion record (`StreamClosed.noCong_rx`). -/
theorem sc_burst_noCong {net? : Option Network} {a : Agreed} {tr : List (Entry Msg)} {x : Rx}
    {m : RecvMore} {t : Nat} {rtt urg : Option Nat} {cv : CongestionVars}
    (hnone : ∀ j, congestionNow (tr.take j) = none) (htw : twLive a (proj tr) = false)
    (hnest : established a (proj tr) = false) :
    StreamClosed deviceMtu net? a (tr ++ Entry.received x m ::
      (TcpLayerTopDataGeneralGoAdvReact.burstEs t rtt urg (some cv) false ++ [])) := by
  have heq : TcpLayerTopDataGeneralGoAdvReact.burstEs t rtt urg (some cv) false ++ [] =
      TcpLayerTopDataGeneralGoAdvCong.headEs t rtt urg ++ [Entry.congestion t cv] := by
    simp [TcpLayerTopDataGeneralGoAdvReact.burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry]
  rw [heq]
  have hhd := TcpLayerTopStreamClosedRx.headEs_noCong t rtt urg
  refine StreamClosed.noCong_rx hnone htw hnest ?_ ?_
  · intro e he
    rcases List.mem_append.mp he with he | he
    · right
      simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
      cases rtt <;> cases urg <;> simp [TcpLayerTopDataProcBurst.optEntry] at he <;>
        rcases he with rfl | rfl <;> exact ⟨trivial, by simp⟩
    · left; rw [List.mem_singleton] at he; exact ⟨t, cv, he⟩
  · intro i t' c' hi e he t'' c'' heq'
    subst heq'
    have hm := List.mem_of_mem_take he
    rcases List.mem_append.mp hm with hm | hm
    · have := (hhd _ hm).2; simp [Entry.isCongestion] at this
    · -- the only congestion record is the last entry: `take i` stops before it
      have hlt : i < (TcpLayerTopDataGeneralGoAdvCong.headEs t rtt urg ++ [Entry.congestion t cv]).length :=
        (List.getElem?_eq_some_iff.mp hi).1
      have hidx : i = (TcpLayerTopDataGeneralGoAdvCong.headEs (M := Msg) t rtt urg).length := by
        by_contra hne'
        have hi' : i < (TcpLayerTopDataGeneralGoAdvCong.headEs (M := Msg) t rtt urg).length := by
          simp at hlt; omega
        rw [List.getElem?_append_left hi'] at hi
        have := (hhd _ (List.mem_of_getElem? hi)).2
        simp [Entry.isCongestion] at this
      subst hidx
      rw [List.take_left'  rfl] at he
      have := (hhd _ he).2
      simp [Entry.isCongestion] at this

#print axioms sc_burst_noCong

/-- **An arrival and a reaction that ends in a loss reaction keep `StreamClosed`** (the SACK
entry on an advancing ACK: the head entries, possibly the pre-entry record, then `.lossDetected`,
the entry's record and `.cwndReduced` when `red`): each congestion record is followed by the
final `.cwndReduced` when ECN is on (`hred`), or no ECT was sent (ECN off), given the arrival
closes its own closures (`hrx`). -/
theorem sc_rx_entry (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    {x : Rx} {m : RecvMore} {t : Nat} {lost : UInt32} {cv : CongestionVars} {red : Bool}
    (hd : List (Entry Msg))
    (hhd : ∀ e ∈ hd, TcpLayerTopStreamClosed.QuietEntry e ∨ ∃ t c, e = .congestion t c)
    (hsend : ∀ e ∈ hd, ∀ y, e.event? ≠ some (.sent y))
    (hred : row.agreed.ecn = .On → red = true)
    (hrx : RxClosed inc.agreed (entries inc.log)
      (.received x m :: (hd ++ Entry.lossDetected t lost :: Entry.congestion t cv ::
        optCwnd red t)) 0 (.received x m)) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (hd ++ Entry.lossDetected t lost :: Entry.congestion t cv :: optCwnd red t)) := by
  refine hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hne)
    hrx ?_
  have hns : ∀ e ∈ (Entry.received x m :: (hd ++ Entry.lossDetected t lost ::
      Entry.congestion t cv :: optCwnd red t) : List (Entry Msg)), ∀ y, e.event? ≠ some (.sent y) := by
    intro e he y
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | rfl | rfl | he
    · simp [Entry.event?]
    · exact hsend e he y
    · simp [Entry.event?]
    · simp [Entry.event?]
    · cases red <;> simp [optCwnd] at he; subst he; simp [Entry.event?]
  -- a congestion record at suffix position `j + 1 ≤ hd.length + 2` is closed
  have hcl : ∀ j t0 c0, j ≤ hd.length + 1 →
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
        (.received x m :: (hd ++ Entry.lossDetected t lost :: Entry.congestion t cv ::
          optCwnd red t)) (j + 1) (.congestion t0 c0) := by
    intro j t0 c0 hj
    cases hecn : row.agreed.ecn
    · apply TcpLayerTopStreamClosedRx.congClosed_of_noEct
      rw [TcpLayerTopStreamClosedRx.ectEver_take_noSend _ _ _ hns]
      exact TcpLayerTopStreamClosedRx.ectEver_false_of_off hm hft hecn
    · have hr := hred hecn
      subst hr
      refine TcpLayerTopStreamClosedRx.congClosed_of_cwndReduced (k := hd.length + 3) (t' := t)
        (by omega) ?_
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        show hd.length + 2 - hd.length = 2 by omega]
      rfl
  intro j e hj
  rcases Nat.lt_or_ge j hd.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj
    rcases hhd e (List.mem_of_getElem? hj) with hq | ⟨t0, c0, rfl⟩
    · exact Or.inl hq
    · exact Or.inr (hcl j t0 c0 (by omega))
  · rw [List.getElem?_append_right hge] at hj
    obtain ⟨d, hd'⟩ : ∃ d, j - hd.length = d := ⟨_, rfl⟩
    rw [hd'] at hj
    rcases d with _ | _ | d
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; left; trivial
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; right; exact hcl j t cv (by omega)
    · simp only [List.getElem?_cons_succ] at hj
      left
      have hmem := List.mem_of_getElem? hj
      cases red <;> simp [optCwnd] at hmem
      subst hmem; trivial

#print axioms sc_rx_entry

end Row
end TcpLayerTopStreamClosedRxCut
