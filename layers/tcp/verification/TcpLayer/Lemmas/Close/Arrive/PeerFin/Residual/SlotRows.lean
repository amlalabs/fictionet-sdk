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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Bounds.SendSeqGo
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Discharging `PeerFinGoInputsResidual` for open-data peer-`<FIN>` arrivals

Discharges the remaining `ProcRowOk`, `RowMatchesInc`, and `AdvReactionOk` / `ReactionStep`
obligations inside `TcpLayerTopCloseArrivePeerFinInputs.PeerFinGoInputsResidual` across open-data
peer-`<FIN>` arrivals (`CloseWait` duplicate `<FIN>`, `Established` bare in-order `<FIN>` on
advancing/same/old ACK, `FinWait2 → TimeWait`, and `FinWait1 → Closing / TimeWait`):

2. **Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure**:
   - `peerFin_slot_rows`, `peerFin_send_window`, `peerFin_send_max_le_buf_and_fin_wf`:
     discharges all 13 ACK-stage `slot_wf` clauses, send window bound, `send_max_le_buf`,
     and `fin_wf` directly from `FinTailKeep c2 c'` and `arrive_ack_with`.
   - `peerFin_closeWait_dup_timers`, `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers`: discharges
     `ColdMaskSound c'`, all 10 `NotBeforeInv` timer clauses (`rto_floor`, `persist_floor`,
     `persist_at_una`, `time_wait_exact`/`time_wait_only`, `user_timeout_valid`,
     `idle_positive_and_eligible`, `idle_deadlines_exact`, `timers_wake_eq`), `from_tw_clear`,
     and all 9 `slot_wf` timer/clock clauses.
   - `peerFin_ts_sync`, `peerFin_closeWait_dup_recv_fields`, `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_recv_fields`,
     `peerFin_log_and_send_fields`, `PeerFinOpenFields`, `peerFin_rowMatchesInc`,
     `peerFin_procRowOk_of_open`: discharges all 33 outer `ProcRowOk` fields (including
     `ack_deadline_armed` via `c'.ack_owed = true ∧ c'.owes = true`,
     `unacked_rto_armed`, `pending_report_pullable`) and 49/59 `RowMatchesInc` fields
     (all 33 log fields, all 5 receive fields, `no_pending_obl`, `ts_sync`, `snd_sync`,
     `state_sync`, `tw_*`, `written_eq`, `send_buf_bytes`, `sent_before`,
     `ack_allowance_sync`, `ack_timer_unacked`, `syn_probe_unanswered`, `settings_reads`,
     `crossing_offers`).
3. **Per-slice discharges of `PeerFinOpenFields` & `AdvReactionOk` / `ReactionStep`**:
   - **Non-advancing ACK shared bundle** (`peerFin_nonAdv_advReactionOk`,
     `peerFin_nonAdv_rto_last_karn_urgent`): unconditionally discharges `AdvReactionOk`
     (with `optRtt = none, optUrg = none, optCong = none, emitCwndRed = false`),
     `ReactionStep ... []`, `Fld.rto_sync`, `Fld.last_send_rto`, `Fld.karn_sync`, and
     `Fld.urgent_sync` whenever `ack.val ≤ c.send.una.val`.
   - **`FinWait2 → TimeWait`** (`TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`, `peerFin_finWait2_procRowOk`):
     proves `c.send.una = c.send.max` (hence `ack ≤ c.send.una` always), discharging
     `AdvReactionOk`, `ReactionStep`, all 34 outer `ProcRowOk` fields, and 56/59
     `RowMatchesInc` fields (including `alive_sync`, `retrans_sync`,
     `retrans_timer_ge_lastSend`, `rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync`,
     `time_wait_exact`).
   - **`Established` bare in-order advancing ACK** (`peerFin_est_bare_adv_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `cong_sync` (all 4 paths),
     `retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend`, and `urgent_sync`
     (55/59 `RowMatchesInc` fields).
   - **`Established` bare in-order same-ACK** (`peerFin_est_bare_same_ack_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `cong_sync`, `rto_sync`,
     `last_send_rto`, `karn_sync`, `urgent_sync`, and `retrans_timer_ge_lastSend`
     (56/59 `RowMatchesInc` fields) and `AdvReactionOk` when quiet.
   - **`Established` bare in-order old-ACK** (`peerFin_est_bare_old_ack_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus `rto_sync`, `last_send_rto`,
     `karn_sync`, `urgent_sync`, and `AdvReactionOk` when quiet (53/59 `RowMatchesInc` fields).
   - **`CloseWait` duplicate `<FIN>`** (`peerFin_closeWait_dup_procRowOk`):
     discharges all 34 outer `ProcRowOk` fields plus unconditional `owed_sync` and
     50/59 `RowMatchesInc` fields (54/59 + `AdvReactionOk` on non-advancing ACK).
   - **`FinWait1` bare in-order `<FIN>`** (`TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync`):
     discharges `FinWait1 → Closing` and `FinWait1 → TimeWait` (`StateSyncAt`, `TwEntered`,
     `TwExactAt`) via `finWait1_fin_closing` and `finWait1_fin_timeWait`.
4. **Minimal `PeerFinGoLeafResidual` & drop-in `peerFin_arrival_plus_of_leaf`**:
   - Exports `PeerFinGoLeafResidual`, `peerFinGoInputsResidual_of_leaf`,
     `peerFinGoPlusStep_of_leaf`, `peerFin_arrival_quiet_plus_of_leaf`, and
     `peerFin_arrival_plus_of_leaf`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArrivePeerFinResidualSlotRows`: the 13 ACK-stage slot_wf clauses, the send window, send_max_le_buf and fin_wf
- `TcpLayerTopCloseArrivePeerFinResidualTimers`: the timer and clock clauses (NotBeforeInv, ColdMaskSound, slot_wf timers) after the ACK stage
- `TcpLayerTopCloseArrivePeerFinResidualRecvFields`: Timestamps sync and the receive fields of the duplicate and bare in-order FIN
- `TcpLayerTopCloseArrivePeerFinResidualOpenFields`: the PeerFinOpenFields bundle, sent_before and the send buffer
- `TcpLayerTopCloseArrivePeerFinResidualBurstLists`: burst entry and reaction list lemmas
- `TcpLayerTopCloseArrivePeerFinResidualRowMatch`: CUBIC sync, RowMatchesInc, ECN hold clock, retransmit armed and ProcRowOk from a match
- `TcpLayerTopCloseArrivePeerFinResidualPin`: the pinned reaction, congestion and cwnd-reduction values of the leaf
- `TcpLayerTopCloseArrivePeerFinResidualEcn`: the ECN state on an accepted peer FIN (tail, advancing, entry and non-advancing)
- `TcpLayerTopCloseArrivePeerFinResidualNonAdv`: the non-advancing ACK bundle: AdvReactionOk, RTO, Karn and urgent fields
- `TcpLayerTopCloseArrivePeerFinResidualBareFields`: owed ACK, Timestamps, probes and outstanding data on a bare in-order FIN
- `TcpLayerTopCloseArrivePeerFinResidualFinWait2`: FIN-WAIT-2 to TIME-WAIT: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualAdvAck`: advancing ACK stage facts: sequence ranges, ACK stage, entry epoch
- `TcpLayerTopCloseArrivePeerFinResidualCloseWaitDup`: CLOSE-WAIT duplicate FIN: owed sync, Timestamps and probes, ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualCongSync`: Fld.cong_sync and ReactionStep on a bare ESTABLISHED FIN
- `TcpLayerTopCloseArrivePeerFinResidualEstBareAdv`: ESTABLISHED bare in-order FIN on an advancing ACK: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualRtoEst`: the RTO estimate after a general peer FIN receive (other_fin)
- `TcpLayerTopCloseArrivePeerFinResidualEstBareNonAdv`: ESTABLISHED bare in-order FIN on a non-advancing ACK: ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualFinWait1`: FIN-WAIT-1 to CLOSING or TIME-WAIT: state sync and ProcRowOk
- `TcpLayerTopCloseArrivePeerFinResidualLeafFields`: the PeerFinGoLeafResidual fields the slices leave open
- `TcpLayerTopCloseArrivePeerFinResidualLeaf`: the drop-in assembly of PeerFinGoInputsResidual from the leaf residual
-/

/-! # TcpLayerTopCloseArrivePeerFinResidual: the 13 ACK-stage slot_wf clauses, the send window, send_max_le_buf and fin_wf -/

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

open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)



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

open TcpLayerTopRowsInvPlus (RowRecords deviceMtu TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 2: Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure -/

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- All 13 ACK-stage `slot_wf` conjuncts, send window bound, and send-sequence bounds
for any open-data peer-`<FIN>` row whose receive tail satisfies `FinTailKeep c2 c'`. -/
theorem peerFin_slot_rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c') (had_eq : c'.ack_delay_ms = c2.ack_delay_ms)
    (hch_eq : c'.challenge = c2.challenge)
    (hsum_eq : c'.tx_base_sum = c2.tx_base_sum) (hlen_eq : c'.tx_max_len = c2.tx_max_len) :
    RingWf (bufLaw laws) c'.send_buffer ∧
    config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
    c'.ack_delay_ms.val ≤ 200 ∧
    c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
    c'.send.iss = c.send.iss ∧
    c'.send.max = c.send.max ∧
    c.send.una.val ≤ c'.send.una.val ∧
    c'.send.una.val ≤ c'.send.next.val ∧
    c'.send.next.val ≤ c'.send.max.val ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    TxChecksumAndMtuOk c' ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
    c'.agreed = c.agreed ∧
    c'.ends = c.ends ∧
    c'.has_rx_ack_window = true ∧
    c'.last_rx_ack_window = sg.window ∧
    c'.settings = c.settings := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have w_sc := (hRows.slot_wf at_ c hslot).send_storage
  have w_kc := (hRows.slot_wf at_ c hslot).sacked_rows
  have w_ad := (hRows.slot_wf at_ c hslot).ack_delay_le
  have w_ch := (hRows.slot_wf at_ c hslot).challenge_le
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, o_un, o_nm, -, -, o_wn, -, -, -, -, -, -, -, -, -, o_rv, -, -, -, -, -, -, -, o_tx,
    -, -, -, -, -, -, -, -⟩ := w_four hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_cong := inRangeFacts.congestion_wf
  have a_rb := inRangeFacts.rtt_bounded
  have a_rcfg := inRangeFacts.rtt_config_kept
  have a_ring := inRangeFacts.send_ring
  have a_slen := inRangeFacts.send_storage_length
  have a_sack := inRangeFacts.sacked_runs
  have a_klen := inRangeFacts.sack_storage_length
  have a_iss := inRangeFacts.iss_kept
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_next := inRangeFacts.next_after
  have a_mw := inRangeFacts.max_window_after
  have a_ends := inRangeFacts.ends_kept
  have a_agr := inRangeFacts.agreed_kept
  have a_sum := inRangeFacts.tx_base_sum_kept
  have a_len := inRangeFacts.tx_max_len_kept
  have a_ad := inRangeFacts.ack_delay_kept
  have a_ch := inRangeFacts.challenge_kept
  have a_settings := inRangeFacts.settings_kept
  have a_has := inRangeFacts.has_rx_ack_window
  have a_last := inRangeFacts.last_rx_ack_window
  obtain ⟨hw1, hw2, -, -⟩ := hwinp hrangeInside
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by norm_num
  have hwin_le : c'.send.window.val ≤ 1073741824 := by
    rw [htk.send]
    by_cases hle : c.send.una.val ≤ ack.val
    · obtain ⟨pos, -, hT, hF⟩ := hw1 hle
      by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
      · rw [(hT (Or.inl hs)).1]; omega
      · cases hcb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) with
        | true => rw [(hT (Or.inr hcb)).1]; omega
        | false => rw [(hF hs hcb).1]; split_ifs <;> omega
    · rw [(hw2 (by omega)).1]; exact o_wn
  refine ⟨by rw [htk.send_buffer]; exact a_ring,
    by rw [htk.send_buffer, a_slen]; exact w_sc,
    by rw [htk.sacked, a_klen]; exact w_kc,
    by rw [had_eq, a_ad]; exact w_ad,
    by rw [hch_eq, htk.settings, a_ch, a_settings]; exact w_ch,
    by rw [htk.send]; exact a_iss,
    by rw [htk.send]; exact a_max,
    by rw [htk.send, a_una]; split <;> omega,
    ?_, ?_, hwin_le,
    by rw [htk.send, a_mw]; exact max_le env.max_window_le hprod,
    by rw [htk.rtt_config, a_rcfg]; exact o_rv,
    by rw [htk.rtt]; exact a_rb,
    by unfold TxChecksumAndMtuOk
       rw [htk.ends, hsum_eq, hlen_eq, a_ends, a_sum, a_len]; exact o_tx,
    by rw [htk.congestion, htk.cc]; exact a_cong,
    by show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked (c'.send.una.val + 1) c'.send.max.val
       rw [htk.sacked, htk.send]; exact a_sack,
    htk.agreed.trans a_agr,
    htk.ends.trans a_ends,
    htk.has_rx_ack_window.trans a_has,
    htk.last_rx_ack_window.trans a_last,
    htk.settings.trans a_settings⟩
  · rw [htk.send, a_una, a_next]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact le_refl _
      · simp only [h2, ↓reduceIte]
        have h3 : ¬ c.send.next.val < ack.val := h2
        omega
    · simp only [h1, ↓reduceIte]; exact o_un
  · rw [htk.send, a_next, a_max]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact hrange.2
      · simp only [h2, ↓reduceIte]; exact o_nm
    · simp only [h1, ↓reduceIte]; exact o_nm

/-- Discharges `ProcRowOk.send_max_le_buf` and `slot_wf`'s `fin_wf` across any open-data
peer-`<FIN>` transition with `FinTailKeep c2 c'` (for `Established`, `CloseWait`, `FinWait2`,
and `FinWait1`). -/
theorem peerFin_send_max_le_buf_and_fin_wf {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val) :
    c'.send.fin = c.send.fin ∧
    (c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) ∧
    (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
    sendEnd c' ≤ sendEnd c ∧ c'.incarnation.isn = c.incarnation.isn := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  have hfinpos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  have h2isn := inRangeFacts.isn_kept
  have hfa := inRangeFacts.fin_transition
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrangeInside
  have hfin2 : c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfa.1 h).2.2.2.2.1) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.1
    · exact ((hfa.2 h).1 h0).2.2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.1
    · simp [IsOpenDataState, h0] at hst
    · simp [IsOpenDataState, h0] at hst
  have hfin' : c'.send.fin = c.send.fin := by rw [htk.send]; exact hfin2
  have hiss' : c'.send.iss.val = c.send.iss.val := by rw [htk.send, h2iss]
  have hmax' : c'.send.max.val = c.send.max.val := by rw [htk.send, h2max]
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [htk.send, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [htk.send_buffer]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]; rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have hilu := env.iss_le_una
  have hulm := env.una_le_max
  have hamax := hrange.2
  have hEnd : sendEnd c' ≤ sendEnd c :=
    TcpLayerTopDataGeneralGoAckBounds.sendEnd_ack_le env.iss_le_una env.max_lim hsmb hfinpos hrange.2
      (by rw [htk.send, h2iss]) hfin' huna' hlen'
  suffices H : (c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) ∧
    (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) from
    ⟨hfin', H.1, H.2, hEnd, htk.isn.trans h2isn⟩
  unfold textStart at hsmb hfinpos hlen' ⊢
  rw [hfin', huna', hlen', hiss', hmax']
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  cases hf : c.send.fin with
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, hp2⟩ := hfinpos at' hf
    dsimp only at hsmb ⊢
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    set t := at'.val
    by_cases hle : u ≤ t
    · have hp1' := hp1 hle
      have hm1 := hfin_flight at' hf hle
      by_cases hadv : u < a
      · simp only [hadv, ↓reduceIte]
        by_cases hle' : a ≤ t
        · simp only [hle', ↓reduceIte]
          exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun _ => by omega, fun h => by omega⟩⟩
        · simp only [hle', ↓reduceIte]
          exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => by omega⟩⟩
      · simp only [hadv, hle, ↓reduceIte]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun _ => by omega, fun h => by omega⟩⟩
    · have hlt : t < u := by omega
      have h0 : b = 0 := hp2 hlt
      simp only [hle, ↓reduceIte, h0, Nat.add_zero] at hsmb
      by_cases hadv : u < a
      · have hnot : ¬ a ≤ t := by omega
        simp only [hadv, hnot, h0, Nat.zero_sub, ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => trivial⟩⟩
      · simp only [hadv, hle, h0, ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => trivial⟩⟩
  | None =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b0 hb0 => by cases hb0⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    by_cases h1 : u < a <;> simp only [h1, ↓reduceIte] <;> omega
  | Queued =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b0 hb0 => by cases hb0⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    by_cases h1 : u < a <;> simp only [h1, ↓reduceIte] <;> omega

end Infrastructure

#print axioms peerFin_slot_rows

#print axioms peerFin_send_max_le_buf_and_fin_wf

end TcpLayerTopCloseArrivePeerFinResidual
