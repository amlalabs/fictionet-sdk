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
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.IdleRestart.PlanOpenZeroOfEmpty
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Conn.EndLimitedCredit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep deviceMtu reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords deviceMtu LastRecords deviceMtu RecordsInv deviceMtu RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

section DischargedSubObligations

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Further Discharged `DataQuietGoResidual` Sub-Obligations (`TcpLayerTopDataArriveQuietResidual`)

Discharges provable sub-obligations of `TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual`
from these modules:

1. **Serial `owed_sync` on `established_adv_accept` and `established_same_quiet`**: proved by
   `TcpLayerTopDataGeneralGoProcFields.adv_owed_sync` and
   `TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice` for every segment: RCV.NXT
   moves forward up to the offered edge the run keeps, and `owed_sync` keeps each owed ACK at or
   below that edge.

2. **Reno AND CUBIC advancing-ACK `AdvReactionOk` outside fast recovery on `established_adv_accept`**:
   - `not_fast2_of_not_fast_and_not_advEntered`: proves `c2.congestion.recovery ≠ .Fast` directly
     from `c.congestion.recovery ≠ .Fast` and `¬ advEntered c c2 ack`.
   - `accept_ack_ece_no_eceCut_congestion`, `adv_ece_no_eceCut_congestion` &
     `adv_cc_ack_of_no_eceCut`: proves that on an advancing ACK in any state but SYN-RECEIVED and
     TIME-WAIT (SND.UNA at ISS or past it), outside fast recovery with `¬ advEntered c c2 ack`
     and `¬ eceCut c sg`, given a receive tail that keeps the congestion state,
     `CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val` (and
     `OpenAck` when `c.settings.algorithm = .Reno`) holds **unconditionally** — with **zero**
     `c.agreed.ecn = .Off` and **zero** `c.send_cold.prev_loss_end = 0#u64` premises.
   - `adv_post_una_any` and `adv_honce_any`: the RTT obligation of every advancing ACK, with or
     without an RTT sample (`TcpLayerTopDataGeneralGoRttInputs.honce_open`).
   - `adv_record_ca_cubic`, `repair_old_cubic`, `record_repair_cubic`, `adv_cubic_record`,
     `adv_cubic_cw_bound_any` (growth bounded through `RowMatchesInc.cubic_sync`,
     `est_adv_cubic_cw_bound`), `adv_open_reaction_ok_any` (cases on the controller) and
     `adv_fast_reaction_ok_any`: `AdvReactionOk` of an advancing ACK without SACK entry, outside
     and in fast recovery, on any open-data, CLOSING or LAST-ACK row past our SYN.

3. **Advancing-ACK `Fld.ecn_sync`** uses the shared readback for an ACK
   without an ECN cut.

4. **Unconditional `ReactionStep` (`hstep`), `fastRetransmitRecord` latch (`hlatch`),
   `Fld.ecn_sync` without `hclock`, `Fld.retrans_timer_ge_lastSend` without `hrtimer_armed`,
   and no-flight `Fld.retrans_sync` on `established_same_quiet` when `¬ eceCut c sg`**:
   - `retrans_timer_ge_lastSend_of_timer_eq`: proves `Fld.retrans_timer_ge_lastSend.holds`
     directly from `c'.timers.retransmit = c.timers.retransmit` (which holds whenever
     `¬ eceCut c sg` by `same_ack_ecn_row`), needing zero `hrtimer_armed` premise.
   - `same_ack_retrans_sync_of_no_flight`: proves `Fld.retrans_sync.holds` whenever
     `¬ (c.send.una.val < c.send.max.val)` (empty send flight).
   - `same_ack_no_eceCut_not_fast_cong_eq` & `same_ack_no_eceCut_not_fast_quietReaction_nil`:
     proves that on an `Established` quiet same-ACK arrival with `¬ eceCut c sg` and
     `c.congestion.recovery ≠ .Fast`, `c'.congestion.cwnd = c.congestion.cwnd`,
     `c'.congestion.ssthresh = c.congestion.ssthresh`, and
     `c'.ecn.reduced_until = c.ecn.reduced_until`, so
     `quietReaction c c' t (decide (eceCut c sg)) = []`.
   - `est_same_ack_quiet_step_and_latch_of_no_eceCut`: proves BOTH `hstep` AND `hlatch` on
     `established_same_quiet` **100% unconditionally** whenever `¬ eceCut c sg`.
   - `est_same_ack_quiet_no_eceCut_procOut` uses the shared same-ACK ECN proof.

5. **Third-duplicate-ACK budget (`hbudget`) and `other_go` universal discharges**:
   - `third_budget_of_gt_one` with `flight_le_outstandingSegments`: `hbudget` on
     `established_same_third`, from `RowRecovery.flight_cover`
     whenever `c'.send_cold.ep_seg_budget.val ≤ 1`.
   - `rxVerd_accept_or_outsideWindow`, `outsideWindow_zeroWindow_of_actionOk`,
     `open_go_checksPass`, `receiveQueueOk_of_untaken_or_nil`,
     `open_data_peerFinSeq_isSome_eq_recv_fin`, `open_data_ourFinAcked_eq`,
     `open_data_crossingAckCompatible`, and `other_go_procOut_of_procRowOk`:
     universal `other_go` discharges for `.outsideWindow` (zero-window allowance +
     `ChecksPass`), `ReceiveQueueOk`, `peerFinSeq.isSome = c.recv.fin`,
     `ourFinAcked`, host fields from `ProcRowOk`, `CrossingAckCompatible`, RTT witness, and
     `old_ack_deadlines`.

6. **The arms of `dataQuietGoPlusStep_of_arms` and drop-in `TcpTopInvPlus` producers**:
   - `dataQuietGoPlusStep_of_arms`: `DataQuietGoPlusStep` from the proved arms (`other_go_unreachable`)
   - `dataQuietEst_plus_of_arms`, `dataQuietOther_plus_of_arms`,
     `dataArrive_plus_of_due_and_arms`.
-/

/-! ## Section 1: Discharged Sub-Obligations on `Established` Pre-FIN `.accept` Slices -/

/-- **`Fld.retrans_timer_ge_lastSend` when `c'.timers.retransmit = c.timers.retransmit`**
(which holds on the same-ACK slice whenever `¬ eceCut c sg` by `same_ack_ecn_row`):
requires zero `hrtimer_armed` premise. -/
theorem retrans_timer_ge_lastSend_of_timer_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hu : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (htimer : c'.timers.retransmit = c.timers.retransmit)
    (hno : synRtoReinit tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) = false) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ running outstanding t0 r0 last
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial hno, hu] at last
  rw [hu, hmax] at outstanding
  rw [htimer] at running ⊢
  exact hm.retrans_timer_ge_lastSend hft running outstanding t0 r0 last

/-- **`Fld.retrans_sync` on the same-ACK slice when `¬ (c.send.una.val < c.send.max.val)`**
(no unacknowledged data in flight): vacuously true since `c'.send.una = c.send.una` and
`c'.send.max = c.send.max`. -/
theorem same_ack_retrans_sync_of_no_flight {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hno_flight : ¬ (c.send.una.val < c.send.max.val)) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ hlt
  rw [huna, hmax] at hlt
  exact (hno_flight hlt).elim

/-- **The data flight against the log's outstanding segments.** The flight from a
lower bound `u` (at or above the row's SND.UNA; the log's SND.UNA) up to SND.MAX,
without the SYN and FIN octets, against the outstanding segments of a log `tr`
that extends the record's log (the sends `FlightCover` names are in it). -/
theorem flight_le_outstandingSegments {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {tr : List (Entry Msg)} {u : U64}
    (h : TcpLayerTopRowRecovery.FlightCover row inc) (four : HasFourTuple row.state)
    (hlog : ∃ rest, tr = entries inc.log ++ rest)
    (hiss : (sndState inc.agreed (proj tr)).iss.isSome = true)
    (hU : (sndState inc.agreed (proj tr)).una = UInt32.ofNat u.val)
    (hN : (sndState inc.agreed (proj tr)).nxt = UInt32.ofNat row.send.max.val)
    (hlo : row.send.una.val ≤ u.val)
    (hspan : row.send.max.val - u.val < 4294967296)
    (hissle : row.send.iss.val ≤ u.val) :
    (row.send.max.val - u.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen row u row.send.max) ≤
      outstandingSegments inc.agreed tr * row.send_cold.largest_flight_segment.val := by
  obtain ⟨rest, rfl⟩ := hlog
  have hS : (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max = 1 ∧
        u.val = row.send.iss.val ∧ u.val < row.send.max.val) ∨
      (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max = 0 ∧
        ¬ (u.val = row.send.iss.val ∧ u.val < row.send.max.val)) := by
    unfold TcpLayerTopCloseArriveCcSpec.recoverySynLen
    by_cases hc : u.val = row.incarnation.send.iss.val ∧ u.val < row.send.max.val
    · exact Or.inl ⟨by split <;> [rfl; contradiction], hc⟩
    · exact Or.inr ⟨by split <;> [contradiction; rfl], hc⟩
  have hF : ∀ p, (match row.incarnation.send.fin with
        | .Sent q => some q.val
        | _ => none) = some p →
      u.val ≤ p → p < row.send.max.val →
      1 ≤ TcpLayerTopCloseArriveCcSpec.recoveryFinLen row u row.send.max := by
    intro p hp h1 h2
    unfold TcpLayerTopCloseArriveCcSpec.recoveryFinLen
    cases hf : row.incarnation.send.fin with
    | None => rw [hf] at hp; simp at hp
    | Queued => rw [hf] at hp; simp at hp
    | Sent q =>
      rw [hf] at hp
      have hqp : q.val = p := Option.some.inj hp
      show 1 ≤ (if u.val ≤ q.val ∧ q.val < row.send.max.val then 1 else 0)
      split
      · exact Nat.le_refl 1
      · rename_i hn
        exact absurd ⟨by omega, by omega⟩ hn
  unfold outstandingSegments
  try dsimp only
  refine data_cover_count u.val row.send.max.val row.send.iss.val
    row.send_cold.largest_flight_segment.val _ _
    (match row.incarnation.send.fin with | .Sent q => some q.val | _ => none) _ hS hF hissle hspan
    (fun k h1 h2 hk hfk => ?_)
  obtain ⟨i, s, n, σ, hi, hs, hseq, c1, c2, c3⟩ := h four k (Nat.le_trans hlo h1) h2 hk
    (fun p hp hkp => by
      apply hfk
      subst hkp
      have hp' : row.incarnation.send.fin = .Sent p := hp
      rw [hp'])
  have hlt : i < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hi).1
  have hi' : (entries inc.log ++ rest)[i]? = some (.sent s n) := by
    rw [List.getElem?_append_left hlt]; exact hi
  have hs' : streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hs
  refine ⟨s.seg.header.seq, ?_, ?_⟩
  · rw [List.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨((entries inc.log ++ rest).take i, .sent s n),
      mem_prefixes_of_getElem hi', ?_⟩
    show (if streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log ++ rest))) (s.seg.header.seq + UInt32.ofNat j))
      then some s.seg.header.seq else none) = some s.seg.header.seq
    have hcond : (streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log ++ rest))) (s.seg.header.seq + UInt32.ofNat j))) = true := by
      rw [hs', Bool.true_and]
      exact List.any_eq_true.mpr ⟨k - σ, List.mem_range.mpr (by omega), by
        show outstanding (sndState inc.agreed (proj (entries inc.log ++ rest)))
          (s.seg.header.seq + UInt32.ofNat (k - σ)) = true
        rw [hseq, ← UInt32.ofNat_add, show σ + (k - σ) = k by omega]
        exact TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ _ _ _ hiss hU hN h1 h2 hspan⟩
    simp only [hcond, ↓reduceIte]
  · rw [hseq, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    simp only [Nat.reducePow]
    omega

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck CubicShape cubicOn_head avoid_tail_zero
  adv_avoid_quiet) in
open TcpLayerTopDataGeneralGoAdvCong (RecordCaClause headEs_noCong headEs_react headEs_quiet3
  congestionNow_head maxSmss_append_le reactionEnd_le_last le_of_round_cases sum_map_le
  sum_filter_le adv_ca_acked adv_repair_acked) in
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split) in
open TcpLayerTopDataGeneralGoReactInputs (RecordRepairClause) in
/-- Every `CcAck` preserves `mss` and `ssthresh`, and either preserves `round_end` or advances
it to `next`. -/
theorem ccAck_frame {alg : congestion.Algorithm} {od nw : congestion.Congestion}
    {una : Nat} {next : U64}
    (h : CcAck alg od nw una next.val) :
    nw.mss = od.mss ∧ nw.ssthresh.val ≤ od.ssthresh.val ∧
      (nw.round_end = od.round_end ∨ nw.round_end = next) := by
  rcases h with ⟨heq, hss, -, -, hround⟩ | ⟨_, hshape⟩
  · refine ⟨by rw [heq], hss, ?_⟩
    rcases hround with ⟨hre, -⟩ | ⟨hre, -⟩
    · exact Or.inl hre
    · exact Or.inr (UScalar.eq_of_val_eq hre)
  · exact ⟨by rw [hshape.1], hshape.2.1, Or.inl (by rw [hshape.1])⟩

open TcpLayerTopDataGeneralGoAdvCongCc (adv_avoid_quiet) in
open TcpLayerTopDataGeneralGoAdvCong (RecordCaClause headEs_quiet3 reactionEnd_le_last
  le_of_round_cases sum_map_le) in
open TcpLayerTopDataGeneralGoSameAckCong (get_after_arrival) in
/-- **`RecordCaClause` for CUBIC (`cubicOn (entries inc.log) = true`)** when `round_end` is kept
or moved to `c.send.max` (RFC 9438 / `adv_avoid_quiet`). -/
theorem adv_record_ca_cubic {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hcw : cubicOn (entries inc.log) = true ∨ nw.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : nw.round_end = c.congestion.round_end ∨ nw.round_end = c.send.max)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordCaClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre_end hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre_end] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_quiet c inc nw x m x.t optRtt optUrg pc hpc hpcw (hcw.imp_right Or.inl) hre avoid
    hi hget hss h1 h2 hocc hstay
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

open TcpLayerTopDataGeneralGoAdvCong (headEs_noCong headEs_react congestionNow_head) in
/-- **`CongestionRecordOk` for CUBIC advancing ACKs outside fast recovery**:
by `TcpLayerTopDataProcTail.congestionStepOk_of_open_ack` and
`TcpLayerTopTimersIdleRestart.cubicCaBounds_ge_of_open_ack_tail` (which proves
`c.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).1` unconditionally), holds
unconditionally whenever `nw.cwnd.val ≤ c.congestion.cwnd.val` (no cwnd growth) or
`c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧ nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val`
(slow start), and in general reduces to `hcw_bound`. -/
theorem adv_cubic_record {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcub : c.congestion.cwnd.val < nw.cwnd.val → cubicOn (entries inc.log) = true)
    (hms : nw.mss = c.congestion.mss)
    (hss : nw.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hcw_bound : c.congestion.cwnd.val < nw.cwnd.val →
      (nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          nw.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        nw.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1)) :
    let cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩
    let tr3 := entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg
    CongestionRecordOk lcfg net inc.agreed tr3 cv ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  intro cv tr3
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -⟩ := hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed (entries inc.log) = false := by
    cases h : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  have hnow : congestionNow tr3 = some pc := by
    show congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) = some pc
    rw [congestionNow_head]
    exact hpc
  have hstep : CongestionStepOk inc.agreed tr3 (some pc) cv := by
    refine TcpLayerTopDataProcTail.congestionStepOk_of_open_ack
      (headEs_react x.t optRtt optUrg) (headEs_noCong x.t optRtt optUrg)
      hnew hep hrec ?_ ?_ ?_
    · show nw.ssthresh.val ≤ pc.ssthresh
      rw [hpss]; exact hss
    · show nw.cwnd.val ≤ pc.cwnd + nw.mss.val ∨ (cubicOn (entries inc.log) = true ∧
        pc.ssthresh < pc.cwnd ∧ nw.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).2)
      rw [hpcw, hms, hpss]
      by_cases hlt : c.congestion.cwnd.val < nw.cwnd.val
      · rcases (hcw_bound hlt).1 with hle | ⟨hss_lt, hle⟩
        · exact Or.inl hle
        · exact Or.inr ⟨hcub hlt, hss_lt, hle⟩
      · exact Or.inl (by omega)
    · intro hcubOn hss_lt
      show nw.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).1
      by_cases hlt : c.congestion.cwnd.val < nw.cwnd.val
      · exact (hcw_bound hlt).2 (by rw [hpss, hpcw] at hss_lt; exact hss_lt)
      · have hge : pc.cwnd ≤ (cubicCaBounds inc.agreed tr3).1 := by
          have hlt_trig := TcpLayerTopDataProcTail.lastTrigger_append_head_react
            (entries inc.log) (.received x m) (headEs x.t optRtt optUrg) rfl
            (headEs_react x.t optRtt optUrg)
          have hdrop : (tr3.drop ((entries inc.log).length + 1)).any Entry.isCongestion = false := by
            show ((entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg).drop
              ((entries inc.log).length + 1)).any Entry.isCongestion = false
            rw [TcpLayerTopDataProcTail.drop_append_head_react]
            exact headEs_noCong x.t optRtt optUrg
          have htake : tr3.take (entries inc.log).length = entries inc.log :=
            TcpLayerTopDataProcTail.take_append_head_react _ _ _
          exact TcpLayerTopTimersIdleRestart.cubicCaBounds_ge_of_open_ack_tail inc.agreed tr3
            hlt_trig hdrop (by rw [htake]; exact hcubOn) (by rw [htake]; exact hnew)
            (by rw [htake]; exact hrec) (by rw [htake]; exact hep)
            (by rw [htake]; exact hpc) hss_lt
        rw [hpcw] at hge
        omega
  refine ⟨⟨by rw [hnow]; exact hstep, by show nw.mss.val ≤ _; rw [hms]; exact hcap, ?_⟩, hrec, hep⟩
  intro pc1 hpc1
  rw [hnow] at hpc1
  obtain rfl := Option.some.inj hpc1
  left
  show nw.mss.val ≤ pc.smss
  rw [hms, hpsm]

/-- Appending reaction entries (an RTT sample, an urgent report, congestion
records, `cwndReduced`, loss detections) preserves the stall and probe
observers of an outstanding position. -/
theorem retrans_obs_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ es) y = stalledSince a tr y ∧
    rtoProbeSince a (tr ++ es) y = rtoProbeSince a tr y := by
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := by
    intro e he
    have h := hes e he
    refine ⟨react_nonTxRx h, fun _ _ eq => ?_, fun _ _ eq => ?_, fun _ _ _ eq => ?_⟩
    all_goals
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases eq
  obtain ⟨_, hstall, _, _⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig a y 0 es tr hquiet hout
  exact ⟨hstall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet a y es tr hquiet hout⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem duplicate_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {window : U16} {ece_block new_sack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) : RetKeep x d := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : RetKeep x first := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ first false firstRun
      exact RetKeep.refl _
    · rw [← ok_inj firstRun]; exact RetKeep.refl _
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, rfl, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      exact firstFrame
    · rw [← ok_inj h]; exact firstFrame
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨credited, creditRun, h⟩ := bind_ok_inv h
    have creditFrame : RetKeep x credited := by
      split at creditRun
      · rewrite [conn.Conn.end_limited_credit_eq] at creditRun
        rw [← ok_inj creditRun]; exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]; exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : RetKeep x third := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame := creditFrame.trans (clear_limited_transmit_rk clearedRun)
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : RetKeep x prepared := by
          split at preparedRun
          · rw [← ok_inj preparedRun]; exact clearedFrame
          · have hkeep := init_recovery_budget_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) preparedRun
            exact clearedFrame.trans (show RetKeep cleared prepared from hkeep)
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : RetKeep x capped := by
          split at cappedRun
          · rw [← ok_inj cappedRun]; exact preparedFrame
          · exact preparedFrame.trans (cap_successive_loss_rk cappedRun)
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : RetKeep x eced := by
          split at ecedRun
          · iterate 3 (obtain ⟨_, _, ecedRun⟩ := bind_ok_inv ecedRun)
            rw [← ok_inj ecedRun]; exact cappedFrame
          · rw [← ok_inj ecedRun]; exact cappedFrame
        obtain ⟨⟨_, _⟩, _, thirdRun⟩ := bind_ok_inv thirdRun
        obtain ⟨⟨send, _⟩, sendRun, thirdRun⟩ := bind_ok_inv thirdRun
        have sameSend : send = eced.send := by
          split at sendRun <;> exact (Prod.mk.inj (ok_inj sendRun)).1.symm
        subst sameSend
        have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) thirdRun
        exact ecedFrame.trans (show RetKeep eced third from hkeep)
      · rw [← ok_inj thirdRun]; exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, rfl, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      exact thirdFrame
    · rw [← ok_inj h]; exact thirdFrame

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- `after_ack` returning `.Go` keeps the retransmission state, the outstanding
time and the send record: only the LAST-ACK close (`.Drop`) rewrites them. -/
theorem after_ack_go_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since ∧ d.send = x.send := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        unfold TcpEffect.armedFinWait2
        split <;> exact ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact ⟨rfl, rfl, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [← hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨rfl, rfl, rfl⟩
  · rw [(noFin acked).2]
    exact ⟨rfl, rfl, rfl⟩

/-- For any non-`TimeWait` row satisfying `Fld.snd_sync` with SYN acknowledged (`ISS < SND.UNA ≤ SND.MAX`),
`zeroWindowRegime inc.agreed inc.proto` agrees with `decide (c.send.window = 0#u64)`. -/
theorem zeroWindowRegime_of_row_snd_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg}
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnot_tw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hum : c.send.una.val ≤ c.send.max.val) :
    zeroWindowRegime inc.agreed inc.proto = decide (c.send.window = 0#u64) := by
  have hss := hsnd hft (Nat.lt_of_lt_of_le hiu hum)
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp only [Bool.true_and, Option.map_some, Option.any_some, hw_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun hv => UScalar.eq_of_val_eq hv, fun hv => congrArg UScalar.val hv⟩

end DischargedSubObligations

/-- ESTABLISHED accepted SYN-free text outside `TailGeometry`, on a row that keeps no FIN of its
own, is a `KeptJoinCase`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.estJoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def EstJoinGeomCase (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .Established → rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinCase laws c c2 c' arv sg ack

/-- FIN-WAIT-1 at SND.UNA = ISS, accepted SYN-free text outside `TailGeometry` on a row that keeps
no FIN of its own is a `KeptJoinFw1IssSlice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw1IssJoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw1IssJoinGeomCase (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait1 → c.send.una = c.send.iss →
    rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw1IssSlice laws c c2 c' arv sg ack

/-- FIN-WAIT-2 accepted SYN-free text outside `TailGeometry` on a row that keeps no FIN of its own
is a `KeptJoinFw2Slice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw2JoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw2JoinGeomCase (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait2 → rxVerd c arv.segment = .accept →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw2Slice laws c c2 c' arv sg ack

/-- FIN-WAIT-1 past our SYN, accepted SYN-free text outside `TailGeometry` on a row that keeps no
FIN of its own is a `KeptJoinFw1QuietSlice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw1JoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw1JoinGeomCase (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait1 → c.send.iss.val < c.send.una.val →
    rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw1QuietSlice laws c c2 c' arv sg ack

#print axioms retrans_timer_ge_lastSend_of_timer_eq
#print axioms same_ack_retrans_sync_of_no_flight
#print axioms ccAck_frame
#print axioms adv_record_ca_cubic
#print axioms adv_cubic_record
#print axioms retrans_obs_append_quiet
#print axioms zeroWindowRegime_of_row_snd_sync
end TcpLayerTopDataArriveQuietResidual
