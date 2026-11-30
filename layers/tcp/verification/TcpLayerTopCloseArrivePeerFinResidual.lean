import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFields
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep

/-! # Discharging `PeerFinGoInputsResidual` for open-data peer-`<FIN>` arrivals

Discharges the remaining `ProcRowOk`, `RowMatchesInc`, and `AdvReactionOk` / `ReactionStep`
obligations inside `TcpLayerTopCloseArrivePeerFinInputs.PeerFinGoInputsResidual` across open-data
peer-`<FIN>` arrivals (`CloseWait` duplicate `<FIN>`, `Established` bare in-order `<FIN>` on
advancing/same/old ACK, `FinWait2 → TimeWait`, and `FinWait1 → Closing / TimeWait`):

2. **Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure**:
   - `peerFin_slot_rows`, `peerFin_send_window`, `peerFin_send_max_le_buf_and_fin_wf`:
     discharges all 13 ACK-stage `slot_wf` clauses, send window bound, `send_max_le_buf`,
     and `fin_wf` directly from `FinTailKeep c2 c'` and `arrive_ack_with`.
   - `peerFin_closeWait_dup_timers`, `peerFin_bare_in_order_timers`: discharges
     `ColdMaskSound c'`, all 10 `NotBeforeInv` timer clauses (`rto_floor`, `persist_floor`,
     `persist_at_una`, `time_wait_exact`/`time_wait_only`, `user_timeout_valid`,
     `idle_positive_and_eligible`, `idle_deadlines_exact`, `timers_wake_eq`), `from_tw_clear`,
     and all 9 `slot_wf` timer/clock clauses.
   - `peerFin_ts_sync`, `peerFin_closeWait_dup_recv_fields`, `peerFin_bare_recv_fields`,
     `peerFin_log_and_send_fields`, `PeerFinOpenFields`, `peerFin_rowMatchesInc`,
     `peerFin_procRowOk_of_open`: discharges all 34 outer `ProcRowOk` fields (including
     `gen_mono`, `ack_deadline_armed` via `c'.ack_owed = true ∧ c'.owes = true`,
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
   - **`FinWait1` bare in-order `<FIN>`** (`peerFin_finWait1_bare_state_sync`):
     discharges `FinWait1 → Closing` and `FinWait1 → TimeWait` (`StateSyncAt`, `TwEntered`,
     `TwExactAt`) via `finWait1_fin_closing` and `finWait1_fin_timeWait`.
4. **Minimal `PeerFinGoLeafResidual` & drop-in `peerFin_arrival_plus_of_leaf`**:
   - Exports `PeerFinGoLeafResidual`, `peerFinGoInputsResidual_of_leaf`,
     `peerFinGoPlusStep_of_leaf`, `peerFin_arrival_quiet_plus_of_leaf`, and
     `peerFin_arrival_plus_of_leaf`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

/-! ## Section 2: Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure -/

section Infrastructure

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

private theorem floor_of_deadline {B E : Type} (x : conn.Conn B E) (now rt : U64)
    (lo : 1000 ≤ x.rtt.rto.val)
    (h : (core.num.U64.saturating_add now (TcpLayerTopCloseSpec.connRtoU64 x)).val ≤ rt.val) :
    min (now.val + max 1000 x.rtt.rto.val) seq.FAR.val ≤ rt.val := by
  rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far] at h
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have uintMax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [uintMax, far] at h
  rw [far, max_eq_right lo]
  omega

/-- All 13 ACK-stage `slot_wf` conjuncts, send window bound, and send-sequence bounds
for any open-data peer-`<FIN>` row whose receive tail satisfies `FinTailKeep c2 c'`. -/
theorem peerFin_slot_rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
  obtain ⟨-, -, -, w_sc, -, w_kc, -, -, w_ad, w_ch, -, -, -, -, -, w_four⟩ :=
    hRows.slot_wf at_ c hslot
  obtain ⟨-, -, o_un, o_nm, -, -, o_wn, -, -, -, -, -, -, -, -, -, o_rv, -, -, -, -, -, -, -, o_tx,
    -, -, -, -, -, -, -, -⟩ := w_four hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, a_cong, a_rb, a_rcfg, a_ring, a_slen, a_sack, a_klen, a_iss, a_una, a_max, a_next,
    a_mw, -, -, a_ends, a_agr, a_sum, a_len, -, -, -, -, -, a_ad, -, -, -, -, -, -, -, -, -, -, -,
    -, -, a_ch, -, -, -, a_settings, -, -, -, -, -, -, -, -, -, -, -, a_has, a_last, -⟩ :=
    hin2 hrange
  obtain ⟨hw1, hw2, -, -⟩ := hwinp hrange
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
    by show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val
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
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos,
    -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hfa⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  have hfin2 : c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfa.1 h).2.2.2.2.2.1) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
    · exact ((hfa.2 h).1 h0).2.2.2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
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
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hilu := env.iss_le_una
  have hulm := env.una_le_max
  have hamax := hrange.2
  refine ⟨hfin', ?_⟩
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

/-- Common timer/clock/idle/reopen readback directly from `arrive_ack_with` (`c2`) on any
open-data state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`). -/
theorem peerFin_ack_stage_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at')
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c2 ∧
    c2.now = c.now ∧ c2.idle = c.idle ∧
    c2.keep_alive_ms = c.keep_alive_ms ∧ c2.user_timeout_ms = c.user_timeout_ms ∧
    c2.keep_alive_owed = c.keep_alive_owed ∧
    c2.keep_alive_from = c.keep_alive_from ∧ c2.last_heard = c.last_heard ∧
    c2.probes_unanswered = c.probes_unanswered ∧
    (c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val) ∧
    (c2.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c2.timers.persist.val) ∧
    PersistWake s'.clock c2 ∧
    c2.timers.time_wait = seq.FAR ∧ c2.incarnation.tw_at_far = false ∧
    c2.timers.ack = c.timers.ack ∧
    (c2.timers.wake.val = min c2.timers.retransmit.val
      (min c2.timers.ack.val (min c2.timers.time_wait.val
        (min c2.timers.persist.val c2.timers.idle.val))) ∨
     c2.timers = c.timers) ∧
    (c.idle = .Off → c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧
      c2.user_timeout_at = seq.FAR) ∧
    1000 ≤ c2.rtt.rto.val ∧ c2.rtt.rto.val ≤ 60000 ∧
    c2.retrans.una_since.val ≤ c.now.val ∧ c2.outstanding_since.val ≤ c.now.val ∧
    (c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val) ∧
    c2.reopen.from_tw = false ∧
    c2.send.iss.val ≤ c2.send.una.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnsr : c.state ≠ .SynReceived := (open_data_state_ne hst).2.2.2.1
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_rlo, o_rhi, -, o_us,
    o_os, -, -, -, -, -, o_ps, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpers_tot, hAck_tot, hTw_tot, -, hsame_tot,
      -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨hcms2, -, -, -, -, -, -, -, -, hiss2, huna2, -, hnxt2, -, -, hnow2, -, hagr2,
    -, -, -, hidle2, -, -, -, -, -, -, hpr2, -, -, hkam2, hutm2, hlh2, hkaf2, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfa_tot⟩ := hin2 hrange
  obtain ⟨old_tw, old_far⟩ := hNB.time_wait_only at_ c hslot hntw
  -- Handle `FinWait2` directly via `arrive_ack_with_sync_total_detail_spec` (`¬ c.send.una < ack`!).
  by_cases hfw2 : c.state = .FinWait2
  · have hns1 : c.state ≠ .FinWait1 := by rw [hfw2]; intro h; cases h
    have hns2 : c.state ≠ .Closing := by rw [hfw2]; intro h; cases h
    have hns3 : c.state ≠ .LastAck := by rw [hfw2]; intro h; cases h
    have hum := hfw2_um hfw2
    have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
    obtain ⟨hrtt2, hreop2, -, ⟨hrt_or, -⟩, hus2, hps2, hos2, hoff2, -⟩ :=
      hsame_tot hns1 hns2 hns3 hrange hnadv
    have hkao2 : c2.keep_alive_owed = c.keep_alive_owed := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa_tot.1 h).2.2.2.2.2.2)
        (fun h => ((hfa_tot.2 h).2.2.2 hns1 hns2 hns3).2.2.2.2.2.2)
    have hack2 : c2.timers.ack = c.timers.ack := hAck_tot hns2 hns3
    obtain ⟨htw2, htwf2, hwake2⟩ := hTw_tot hns2 hns3
    have hus2_le : c2.retrans.una_since.val ≤ c.now.val := by
      rcases hus2 with h | h
      · rw [h]; exact o_us
      · rw [h]
    have hos2_le : c2.outstanding_since.val ≤ c.now.val := by
      rcases hos2 with h | h
      · rw [h]; exact o_os
      · rw [h]
    have hps2_le : c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val := by
      rcases hps2 with h | h
      · rw [h]; exact o_ps
      · exact Or.inl h
    refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      ?rtoFw2, ?persFw2, ?persWFw2, htw2.trans old_tw, htwf2.trans old_far, hack2, hwake2,
      ?idleOffFw2, by rw [hrtt2]; exact o_rlo, by rw [hrtt2]; exact o_rhi,
      hus2_le, hos2_le, hps2_le,
      ?fromTwFw2, by rw [hiss2, huna2]; simp [hnadv]; exact env.iss_le_una⟩
    case rtoFw2 =>
      intro finite
      rw [hrtt2]
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢; exact hNB.rto_floor at_ c inc hact finite
      · rw [armed]; exact ⟨c.now.val, le_rfl, floor_of_deadline c c.now _ o_rlo (le_of_eq rfl)⟩
    case persFw2 =>
      intro finite
      rcases hpers_tot with hpers2 | hpers2
      · rw [hpers2] at finite ⊢
        exact hNB.persist_floor at_ c inc hact finite
      · exact absurd hpers2 finite
    case persWFw2 =>
      intro finite
      rcases hpers_tot with hpers2 | hpers2
      · have oldFinite : c.timers.persist ≠ seq.FAR := by rw [hpers2] at finite; exact finite
        rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
        · left; rw [hnxt2, huna2]; simp only [hnadv, ↓reduceIte]; exact eq
        · right; exact ⟨by rw [hagr2]; exact stamps, by rw [hpers2]; exact bound.trans (Nat.add_le_add_right hclk 1)⟩
      · exact absurd hpers2 finite
    case idleOffFw2 =>
      intro hoff0
      obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
      have cFar : c.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
      obtain ⟨w1, w2, w3⟩ := hoff2 hoff0
      exact ⟨w1.trans cFar, w2.trans f_ka, w3.trans f_ut⟩
    case fromTwFw2 =>
      rw [hreop2]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr
  obtain ⟨step3, c3, r, hrun3, _, r_now, -, -, -, -, r_kao, r_ack, r_pers, r_tw, r_same, -, r_obs,
      r_held, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  have hcase : c2 = r ∨
      (c.state = .FinWait1 ∧
        ((c.idle = .Off ∧ c2 = { r with incarnation.state := .FinWait2, changed := true }) ∨
         (c.idle = .On ∧ ∃ idl w : U64,
           let r2 := { r with incarnation.state := .FinWait2, changed := true }
           c2 = { r2 with
             incarnation.timers := { r.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal r2,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal r2 } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal r2).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal r2).val ∧
           w.val = min r.timers.retransmit.val
             (min r.timers.ack.val (min r.timers.time_wait.val (min r.timers.persist.val idl.val)))))) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exfalso
      have hfn := hRows.est_fin_none at_ c hslot h0
      rw [hfn] at h; cases h
    · right
      refine ⟨h0, ?_⟩
      obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h h0
      have hr_idle : r.idle = c.idle := by
        cases hri : r.idle with
        | Off =>
          have e := hfw_off hri
          have : c2.idle = .Off := by rw [e]; exact hri
          rw [hidle2] at this; exact this.symm
        | On =>
          obtain ⟨_, _, e, _, _⟩ := hfw_on hri
          have : c2.idle = .On := by rw [e]; exact hri
          rw [hidle2] at this; exact this.symm
      cases hid : c.idle with
      | Off => exact Or.inl ⟨rfl, hfw_off (hr_idle.trans hid)⟩
      | On =>
        obtain ⟨idl, w, hc2eq, hidlv, hwv⟩ := hfw_on (hr_idle.trans hid)
        exact Or.inr ⟨rfl, idl, w, hc2eq, hidlv, hwv⟩
    · exact absurd h0 hfw2
    · exfalso
      cases hsf : c.send.fin with
      | None | Queued => rw [hsf] at h; cases h
      | Sent at' => exact hcw_fin h0 at' hsf
    · simp [IsOpenDataState, h0] at hst
    · simp [IsOpenDataState, h0] at hst
  have hcr : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.reopen = r.reopen ∧ c2.keep_alive_owed = r.keep_alive_owed ∧
      c2.timers.retransmit = r.timers.retransmit ∧ c2.timers.persist = r.timers.persist ∧
      c2.timers.time_wait = r.timers.time_wait ∧ c2.timers.ack = r.timers.ack ∧
      c2.incarnation.tw_at_far = r.incarnation.tw_at_far ∧ c2.probes_unanswered = r.probes_unanswered := by
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, _, _, h, _, _⟩⟩ <;> rw [h] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rRange : 1000 ≤ r.rtt.rto.val ∧ r.rtt.rto.val ≤ 60000 := by
    by_cases hadv : c.send.una.val < ack.val
    · by_cases hsa : c.send.iss.val < c.send.una.val
      · exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
          (r_obs hsa hadv).2 (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
      · have heq : c.send.una = c.send.iss :=
          UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
        obtain ⟨step5, c5, hrun5, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight
        rw [hgo] at hrun5
        obtain ⟨-, hc5⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun5)
        obtain ⟨x, _, cfg, began, obs, -⟩ := syn heq hadv
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began o_rlo o_rhi
        rw [← hcr.1, hc5]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c5) obs
          (cfg.trans (hNB.rtt_min_floor at_ c hslot).2) lo hi
    · rw [(r_same hadv).1]; exact ⟨o_rlo, o_rhi⟩
  have rClocks : r.retrans.una_since.val ≤ c.now.val ∧ r.outstanding_since.val ≤ c.now.val ∧
      (r.retrans.probe_since = seq.FAR ∨ r.retrans.probe_since.val ≤ c.now.val) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨us, ps, os, -, -, -⟩, -, -, -⟩ := r_adv hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us with h | h
        · rw [h]; exact o_us
        · rw [h]
      · rcases os with h | h
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]; exact o_os
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
    · obtain ⟨-, -, -, -, us, ps, os, -, -⟩ := r_same hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us with h | h
        · rw [h]; exact o_us
        · rw [h]
      · rcases os with h | h
        · rw [h]; exact o_os
        · rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
  refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hcr.2.2.2.2.1.trans r_kao, hkaf2, hlh2, hpr2,
    ?rto, ?persF, ?persW, hcr.2.2.2.2.2.2.2.1.trans (r_tw.1.trans old_tw),
    hcr.2.2.2.2.2.2.2.2.2.1.trans (r_tw.2.1.trans old_far),
    hcr.2.2.2.2.2.2.2.2.1.trans r_ack, ?wake, ?idleOff,
    by rw [hcr.1]; exact rRange.1, by rw [hcr.1]; exact rRange.2,
    by rw [hcr.2.1]; exact rClocks.1, by rw [hcr.2.2.1]; exact rClocks.2.1,
    by rw [hcr.2.1]; exact rClocks.2.2, ?fromTw,
    by rw [hiss2, huna2]; have := env.iss_le_una; split <;> omega⟩
  case rto =>
    intro finite
    rw [hcr.2.2.2.2.2.1] at finite ⊢
    rw [hcr.1]
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨-, -, -, rt, -, -⟩, -, -, -⟩ := r_adv hadv
      have deadline : (core.num.U64.saturating_add c.now
          (TcpLayerTopCloseSpec.connRtoU64 r)).val ≤ r.timers.retransmit.val := by
        rcases rt with far | running | ⟨full, noEcho, hold, _⟩
        · exact absurd far finite
        · exact running
        · have := r_held hadv full (Or.inl ⟨noEcho, hold⟩)
          rw [r_now] at this; exact this
      exact ⟨c.now.val, le_rfl, floor_of_deadline r c.now _ rRange.1 deadline⟩
    · obtain ⟨hrtt, -, -, ⟨hrt_or, -⟩, -⟩ := r_same hadv
      rw [hrtt]
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢
        exact hNB.rto_floor at_ c inc hact finite
      · rw [armed]
        exact ⟨c.now.val, le_rfl, floor_of_deadline c c.now _ o_rlo (le_of_eq rfl)⟩
  case persF =>
    intro finite
    rw [hcr.2.2.2.2.2.2.1, r_pers] at finite ⊢
    exact hNB.persist_floor at_ c inc hact finite
  case persW =>
    intro finite
    have oldFinite : c.timers.persist ≠ seq.FAR := by
      rw [hcr.2.2.2.2.2.2.1, r_pers] at finite; exact finite
    rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
    · left
      rw [hnxt2, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have hlt : c.send.next < ack := by
          change c.send.next.val < ack.val; rw [eq]; exact hadv
        simp only [hadv, ↓reduceIte, hlt]
      · simp only [hadv, ↓reduceIte]; exact eq
    · right
      refine ⟨by rw [hagr2]; exact stamps, ?_⟩
      rw [hcr.2.2.2.2.2.2.1, r_pers]
      exact bound.trans (Nat.add_le_add_right hclk 1)
  case wake =>
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, idl, w, h, _, hwv⟩⟩
    · rw [h]; exact r_tw.2.2
    · rw [h]; exact r_tw.2.2
    · left; rw [h]; exact hwv
  case idleOff =>
    intro hoff0
    obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
    have rOff : r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
        r.user_timeout_at = c.user_timeout_at := by
      by_cases hadv : c.send.una.val < ack.val
      · exact (r_adv hadv).2.1 hoff0
      · exact (r_same hadv).2.2.2.2.2.2.2.1 hoff0
    have cFar : c.timers.idle = seq.FAR := by
      apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨hon0, _⟩⟩
    · rw [h]; exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [h]; exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [hoff0] at hon0; cases hon0
  case fromTw =>
    rw [hcr.2.2.2.1]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr

/-- Unified timer, clock, `ColdMaskSound`, and `from_tw_clear` bundle for a `CloseWait`
duplicate `<FIN>` (`c.state = .CloseWait`, `c.recv.fin = true`, `rxVerd = .accept`). -/
theorem peerFin_closeWait_dup_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    c'.timers.ack = c.timers.ack ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.outstanding_since = c2.outstanding_since ∧ c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfin)
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, w_four⟩ := hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at' := by
    intro _ at' hsf
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
    have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    have hof1 : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hmatch0.fin_sent_iff hft).1 at' hsf
    obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
    rw [hcw] at htw0 hcl0 hla0 hofa0
    cases hac : activeClose inc.agreed inc.proto with
    | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
    | false => unfold lastAck at hla0; simp [hac, hof1, hpf1] at hla0
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo
      (fun h => by rw [hcw] at h; cases h) hcw_fin hclk
  -- Accepted or let through by the zero-window allowance: the tail is the same but for the
  -- timestamp and CE steps, which only an acceptable segment takes.
  obtain ⟨_, _, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  obtain ⟨hc5shape, _, _, h5rt, h5ack, h5tw, h5pers, h5wake, h5cms, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have htext := arrive_text_closeWait_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 sg bytes hcw5 (by rw [hrecv5]; exact hrfin) hfin_u8 (by rw [hrecv5]; exact env.next_lim)
  rw [htext] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6
  obtain ⟨_, hshape, hown, -⟩ := htail (by change c5.state ≠ .Closed; rw [hcw5]; intro h; cases h)
  have hc'eq : c' = { c5 with incarnation.ack_owed := true, owes := true } := by
    rw [hshape, (hown rfl).1, (hown rfl).2]
  -- `c'` agrees with `c5` on all timer, clock, cold_mask, and config fields.
  have hcms' : ColdMaskSound c' := by
    have hcms5 : ColdMaskSound c5 := h5cms hcms2
    rw [hc'eq]; exact hcms5
  have hnow' : c'.now = c.now := by rw [hc'eq]; change c5.now = _; rw [hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by rw [hc'eq]; change c5.idle = _; rw [hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c5.keep_alive_ms = _; rw [hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c5.user_timeout_ms = _; rw [hc5shape]; exact hutm2
  have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq]; exact h5rt
  have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq]; exact h5ack.trans hack2
  have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq]; exact h5pers
  have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq]; exact h5tw.trans htw2
  have htwf' : c'.incarnation.tw_at_far = false := by
    rw [hc'eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
  have hrtt' : c'.rtt = c2.rtt := by rw [hc'eq]; change c5.rtt = _; rw [hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by rw [hc'eq]; change c5.retrans = _; rw [hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c5.outstanding_since = _; rw [hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [hc'eq]; change c5.reopen = _; rw [hc5shape]
  have hsend' : c'.send = c2.send := by rw [hc'eq]; change c5.send = _; rw [hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [hc'eq]; change c5.agreed = _; rw [hc5shape]
  have htm_eq : c'.timers = c5.timers := by rw [hc'eq]
  have hka_eq : c'.keep_alive_at = c5.keep_alive_at := by rw [hc'eq]
  have hut_eq : c'.user_timeout_at = c5.user_timeout_at := by rw [hc'eq]
  have hkao_eq : c'.keep_alive_owed = c5.keep_alive_owed := by rw [hc'eq]
  have hkaf_eq : c'.keep_alive_from = c5.keep_alive_from := by rw [hc'eq]
  have hlh_eq : c'.last_heard = c5.last_heard := by rw [hc'eq]
  have hpr_eq : c'.probes_unanswered = c5.probes_unanswered := by rw [hc'eq]
  -- Extract `c5.probes_unanswered = 0` when `c.idle = .On` directly from `hc3` (`alive.Conn.heard`).
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      by_cases hAS : isAcc = true ∧ c3.agreed.stamps = .On
      · obtain ⟨hA, hs⟩ := hAS
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
      · rw [hc4b (fun hA => by cases hs : c3.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- Also extract `c2.nagle`, `c2.opened`, `c2.tos`, `c2.hop_limit` from `arrive_ack_with_sync_total_spec`.
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2, -,
      -, -, -, -, -, -, -, -, -, htos2, hhop2, -⟩ := hin2' hr
    rw [hc'eq]
    exact ⟨by change c5.nagle = _; rw [hc5shape]; exact hn2,
      by change c5.opened = _; rw [hc5shape]; exact hop2,
      by change c5.tos = _; rw [hc5shape]; exact htos2,
      by change c5.hop_limit = _; rw [hc5shape]; exact hhop2⟩
  have hidle_cl :
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
      (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨e_tm, e_ka, e_ut, e_kao, e_kaf, e_lh, _⟩ := h5off (hidle2.trans hid0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hid0
      obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨-, -, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := hka_eq.trans (e_ka.trans w2)
      have ut' : c'.user_timeout_at = seq.FAR := hut_eq.trans (e_ut.trans w3)
      have kao' : c'.keep_alive_owed = .No := hkao_eq.trans (e_kao.trans (hkao2.trans f_kao))
      have idl' : c'.timers.idle = seq.FAR := by rw [htm_eq, e_tm]; exact w1
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd idl' hne,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun hon => by rw [hidle', hid0] at hon; cases hon⟩,
        by rw [hkaf_eq, e_kaf, hkaf2, hnow']; exact o_kaf,
        by rw [hlh_eq, e_lh, hlh2, hnow']; exact o_lh,
        fun hon => by rw [hidle', hid0] at hon; cases hon⟩
    | On =>
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := h5on (hidle2.trans hid0)
        (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
        (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        hisu2 (by rw [hnow2]; exact hos2)
      -- Transfer `IdleClauses c5` to `c'` (`c' = { c5 with ack_owed := true, owes := ... }`)
      have hcl' : IdleClauses c' := by
        rw [hc'eq]
        exact ⟨hcl.idle_min, hcl.ka_exact, hcl.ut_exact, hcl.ut_valid, hcl.idle_pos⟩
      refine ⟨hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, (fun _ => hkao_eq.trans e_kao),
          (fun hoff => by rw [hidle', hid0] at hoff; cases hoff),
          (fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩)⟩,
        by rw [hkaf_eq, e_kaf, hnow2, hnow'],
        by rw [hlh_eq, e_lh, hnow2, hnow'],
        fun _ => ⟨hpr_eq.trans (hpr5_on hid0), hlh_eq.trans (e_lh.trans hnow2),
          hkaf_eq.trans (e_kaf.trans hnow2)⟩⟩
  refine ⟨hcms', hrt', hack', hpers', htw', htwf',
    by rw [hrt', hnow', hrtt']; exact hrto2,
    by rw [hpers', hnow']; exact hpersF2,
    by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
    hidle_cl.1, hidle_cl.2.1, hidle_cl.2.2.1, ?wake,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hidle_cl.2.2.2.1, by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hidle_cl.2.2.2.2.1,
    by rw [hretrans', hnow']; exact hps2,
    hidle', by rw [hc'eq]; change c5.ack_delay_ms = _; rw [hc5shape],
    by rw [hc'eq]; change c5.challenge = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_base_sum = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_max_len = _; rw [hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm', hidle_cl.2.2.2.2.2, hos',
    by rw [hc'eq]; change c5.probe_answered = _; rw [hc5shape]⟩
  case wake =>
    rw [htm_eq]
    rcases h5wake with hw | hw
    · exact hw
    · rw [hw]
      rcases hwake2 with hw2 | hw2
      · exact hw2
      · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot

/-- Unified timer, clock, `ColdMaskSound`, and `from_tw_clear` bundle for a bare in-order `<FIN>`
on `Established`, `FinWait1`, or `FinWait2` (handling both `→ TimeWait` and `→ CloseWait`/`Closing`). -/
theorem peerFin_bare_in_order_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (_hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (_hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true)
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    (c'.state = .TimeWait → TwEntered c c') ∧
    (c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.persist = c2.timers.persist ∧
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.recv.irs = c.recv.irs ∧ c'.recv.edge = c.recv.edge ∧
    c'.recv.unacknowledged = c.recv.unacknowledged ∧
    (c'.state = .TimeWait → c'.keep_alive_owed = .No) ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, w_four⟩ := hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge_lim, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · rw [h0] at hst2; exact Or.inl hst2
    · cases hsf : c.send.fin with
      | Sent at' =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · rw [h0] at hst2; exact Or.inr (Or.inr hst2)
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo hfw2_um
      (fun h => by rcases hst with h0 | h0 | h0 <;> rw [h0] at h <;> cases h) hclk
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, _, _, h5rt, h5ack, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a
      (fun h => hc5b (fun hc => h hA hc))
  have hst5 : c5.state = c2.state := by rw [hc5shape]
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hst5]; exact hst2_open
  have hlim1 : c5.recv.next.val + 1 < seq.LIMIT.val := by
    rw [hrecv5]; have hlt : c.recv.next.val < c.recv.edge.val := hroom; omega
  have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 c5 sg bytes hst5_open hfin' hsyn'
    (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
    (by rw [hrecv5]; exact hpos)
  obtain ⟨c6', hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 (by rw [hrecv5]; exact hroom) (by rw [hrecv5]; exact hfresh) hlim1
  rw [hbare, htailFin] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6.symm
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < seq.LIMIT.val; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, _, cm, _, hcms1, hestF, hfw1F, hfw2F, -⟩ :=
    hfreshSpec (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  let c1 : conn.Conn Bf Rn :=
    { c5 with
      incarnation.cold_mask := cm,
      incarnation.recv := { c5.incarnation.recv with next := next1, fin := true },
      early := { c5.early with len := 0#usize, dropped := 0#u64 } }
  -- Classify `c6` into two cases: (A) stays non-TW (`CloseWait` or `Closing`), or (B) enters `TimeWait`.
  have h6case :
      ((c6.state = .CloseWait ∨ c6.state = .Closing) ∧
        ((c5.idle = .Off ∧ c6 = { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }) ∨
         (c5.idle = .On ∧ ∃ idl w : U64,
           let c2f := { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }
           c6 = { c2f with
             incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal c2f,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal c2f } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal c2f).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal c2f).val ∧
           w.val = min c1.incarnation.timers.retransmit.val
             (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val
               (min c1.incarnation.timers.persist.val idl.val)))))) ∨
      (∃ tm : conn.Timers,
        c6 = { c1 with
          incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c5.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) := by
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      left; cases hid : c5.idle with
      | Off => have e := hoff hid; exact ⟨Or.inl (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
      | On =>
        obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
        exact ⟨Or.inl (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        left; cases hid : c5.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        left; cases hid : c5.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : c5.send.una.val > at0.val
        · exact Or.inr (hacked hgt)
        · obtain ⟨hoff, hon⟩ := hpend hgt
          left; cases hid : c5.idle with
          | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
          | On =>
            obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
            exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · exact Or.inr (hfw2F h5)
  have hncl6 : c6.state ≠ .Closed := by
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · rw [h0]; intro h; cases h
    · rw [h0]; intro h; cases h
    · rw [e]; intro h; cases h
  obtain ⟨_, _, hncl_tail⟩ := htail hA
  obtain ⟨u, _, hc'eq⟩ := hncl_tail hncl6
  -- Common fields kept from `c5` to `c6` and `c'`.
  have hkeep56 :
      ColdMaskSound c6 ∧ c6.now = c5.now ∧ c6.idle = c5.idle ∧
      c6.keep_alive_ms = c5.keep_alive_ms ∧ c6.user_timeout_ms = c5.user_timeout_ms ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧ c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧ c6.probes_unanswered = c5.probes_unanswered ∧
      c6.rtt = c5.rtt ∧ c6.retrans = c5.retrans ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.reopen = c5.reopen ∧ c6.send = c5.send ∧ c6.agreed = c5.agreed ∧
      c6.ack_delay_ms = c5.ack_delay_ms ∧ c6.challenge = c5.challenge ∧
      c6.tx_base_sum = c5.tx_base_sum ∧ c6.tx_max_len = c5.tx_max_len ∧
      c6.nagle = c5.nagle ∧ c6.opened = c5.opened ∧ c6.tos = c5.tos ∧ c6.hop_limit = c5.hop_limit ∧
      c6.recv.irs = c5.recv.irs ∧ c6.recv.edge = c5.recv.edge ∧
      c6.recv.unacknowledged = c5.recv.unacknowledged := by
    have hcms6 : ColdMaskSound c6 := by
      rcases h6case with ⟨hst6, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> (simp only [h5] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [hc4b (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2, -,
      -, -, -, -, -, -, -, -, -, htos2, hhop2, -⟩ := hin2' hr
    rw [hc'eq]
    exact ⟨by change c6.nagle = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hn2,
      by change c6.opened = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hop2,
      by change c6.tos = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact htos2,
      by change c6.hop_limit = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hhop2⟩
  have hnow' : c'.now = c.now := by
    rw [hc'eq]; change c6.now = _; rw [hkeep56.2.1, hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by
    rw [hc'eq]; change c6.idle = _; rw [hkeep56.2.2.1, hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c6.keep_alive_ms = _; rw [hkeep56.2.2.2.1, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c6.user_timeout_ms = _; rw [hkeep56.2.2.2.2.1, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by
    rw [hc'eq]; change c6.rtt = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by
    rw [hc'eq]; change c6.retrans = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c6.outstanding_since = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by
    rw [hc'eq]; change c6.reopen = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hsend' : c'.send = c2.send := by
    rw [hc'eq]; change c6.send = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by
    rw [hc'eq]; change c6.agreed = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait := by
    rw [hc'eq]
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (by rw [e]))
  have hft' : HasFourTuple c'.state := by
    rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [hc'eq]; change c6.keep_alive_owed = _
    rw [hkeep56.2.2.2.2.2.1, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    rw [hc'eq]
    exact ⟨by change c6.keep_alive_owed = _; rw [hkeep56.2.2.2.2.2.1]; exact e_kao,
      by change c6.keep_alive_from = _; rw [hkeep56.2.2.2.2.2.2.1, e_kaf]; exact hnow2,
      by change c6.last_heard = _; rw [hkeep56.2.2.2.2.2.2.2.1, e_lh]; exact hnow2,
      by change c6.probes_unanswered = _; rw [hkeep56.2.2.2.2.2.2.2.2.1]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.keep_alive_from.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.1, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.last_heard.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.2.1, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  -- Now finish all timer / idle clauses by splitting on `h6case`.
  have htimers :
      (c'.state = .TimeWait → TwEntered c c') ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧
        c'.timers.ack = c.timers.ack ∧
        c'.timers.persist = c2.timers.persist ∧
        c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
      (c'.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧
          min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s'.clock c' ∧
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) := by
    rcases h6case with ⟨hst6, h6off | h6on⟩ | ⟨tm, h6tw, htm_rt, htm_ack, htm_p, htm_i, htm_tw, htm_wk⟩
    · obtain ⟨h5off_id, h6eq⟩ := h6off
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hoff0 : c.idle = .Off := by rw [← hidle2, ← h5id]; exact h5off_id
      obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact h5rt
      have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq, h6eq]; exact h5ack.trans hack2
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
      have ka' : c'.keep_alive_at = seq.FAR := by rw [hc'eq, h6eq]; exact e_ka.trans w2
      have ut' : c'.user_timeout_at = seq.FAR := by rw [hc'eq, h6eq]; exact e_ut.trans w3
      have idl' : c'.timers.idle = seq.FAR := by rw [hc'eq, h6eq]; change c5.timers.idle = _; rw [e_tm]; exact w1
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6eq]
        change c5.timers.wake.val = min c5.timers.retransmit.val
          (min c5.timers.ack.val (min c5.timers.time_wait.val (min c5.timers.persist.val c5.timers.idle.val)))
        rcases h5wake with hw | hw
        · exact hw
        · rw [hw]
          rcases hwake2 with hw2 | hw2
          · exact hw2
          · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        fun h => absurd ut' h, fun h => absurd idl' h,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
          fun _ => ⟨ka', ut', hkao_tw⟩, fun hon => by rw [hidle', hoff0] at hon; cases hon⟩,
        hwake'⟩
    · obtain ⟨h5on_id, idl, w, h6eq, hidlv, hwv⟩ := h6on
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hon0 : c.idle = .On := by rw [← hidle2, ← h5id]; exact h5on_id
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact h5rt
      have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq, h6eq]; exact h5ack.trans hack2
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
      have hka_eq' : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hut_eq' : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hidl_eq' : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
        rw [hc'eq, h6eq]; exact hidlv
      obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
      have hcl' := idleClauses_of_rearm c' (hidle'.trans hon0) hft'
        (by rw [hkam']; exact o_kam) (by rw [hutm']; exact o_utm)
        e_kao e_pr0 (e_kaf.trans hnow'.symm) (by rw [hos', hnow']; exact hos2)
        (by rw [hsend']; exact hisu2) hka_eq' hut_eq' hidl_eq'
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, fun _ => e_kao,
          (fun hoff => by rw [hidle', hon0] at hoff; cases hoff),
          fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩⟩,
        by rw [hc'eq, h6eq]; exact hwv⟩
    · have hst_tw : c'.state = .TimeWait := by rw [hc'eq, h6tw]
      have h5now : c5.now = c.now := by rw [hc5shape]; exact hnow2
      have htw_ent : TwEntered c c' := by
        rw [hc'eq, h6tw]
        exact ⟨rfl, htm_rt, htm_ack, htm_p, htm_i, by rw [htm_tw, h5now], htm_wk, rfl, rfl,
          by rw [h5now]⟩
      have hle_far : tm.time_wait.val ≤ seq.FAR.val := by rw [htm_tw]; exact Nat.min_le_right _ _
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6tw]
        change tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))
        rw [htm_wk, htm_rt, htm_ack, htm_p, htm_i]
        simp only [Nat.min_self, Nat.min_eq_left hle_far, Nat.min_eq_right hle_far]
      refine ⟨fun _ => htw_ent, fun h => absurd hst_tw h,
        fun h => absurd htw_ent.retransmit h, fun h => absurd htw_ent.persist h,
        fun h => absurd htw_ent.persist h, fun h => absurd htw_ent.user_timeout h,
        fun h => absurd htw_ent.idle h,
        ⟨by rw [htw_ent.idle, htw_ent.keep_alive, htw_ent.user_timeout, Nat.min_self],
          fun _ => hkao_tw, fun _ => ⟨htw_ent.keep_alive, htw_ent.user_timeout, hkao_tw⟩,
          fun _ => ⟨by rw [htw_ent.keep_alive]; simp [keepAliveDeadline, hst_tw],
            by rw [htw_ent.user_timeout]; simp [userTimeoutDeadline, hst_tw]⟩⟩,
        hwake'⟩
  -- the receive tail keeps the ACK stage's probe answer
  have h6pa : c6.probe_answered = c5.probe_answered := by
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩ <;> rw [e]
  have hpa' : c'.probe_answered = c2.probe_answered := by
    rw [hc'eq]; change c6.probe_answered = _; rw [h6pa, hc5shape]
  refine ⟨by rw [hc'eq]; exact hkeep56.1, hst'3, htimers.1, htimers.2.1, htimers.2.2.1,
    htimers.2.2.2.1, htimers.2.2.2.2.1, htimers.2.2.2.2.2.1, htimers.2.2.2.2.2.2.1,
    htimers.2.2.2.2.2.2.2.1, htimers.2.2.2.2.2.2.2.2,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle',
    by rw [hc'eq]; change c6.ack_delay_ms = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.challenge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_base_sum = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_max_len = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm',
    by rw [hc'eq]; change c6.recv.irs = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrecv5],
    by rw [hc'eq]; change c6.recv.edge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrecv5],
    by rw [hc'eq]; change c6.recv.unacknowledged = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hrecv5],
    fun _ => hkao_tw,
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩, hpa'⟩

/-- Discharges `Fld.ts_sync` across `arrive_ack_with` + `heard` + `note_timestamp` + `arrive_fin`
+ reaction entries `es` for both `CloseWait` duplicate `<FIN>` and bare in-order `<FIN>`. -/
theorem peerFin_ts_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (_hnss' : c'.state ≠ .SynSent)
    (htr_keep : ∀ _c3 c4 c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c5.ts_recent = c4.ts_recent → c5.last_ack_sent = c4.last_ack_sent →
      c5.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at →
      c' = { c6 with owes := c'.owes } →
      c'.ts_recent = c4.ts_recent ∧ c'.last_ack_sent = c4.last_ack_sent ∧
      c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  let x := openRx c c.now.val bts arv .process ceHon q samp
  refine TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l) (nm := slotRecordId at_ c) hes ?_
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨_, _, hncl_tail⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2now, -, h2agr, -, -, -, -, h2rec,
    h2las, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, -, -, -, -, -, -, -, -, -,
    h2tsat, h2tsb, -⟩ := hin2 hrange
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
        cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]; exact ⟨rfl, rfl, rfl⟩
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [htk.send_cold]; exact h2tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [htk.send_cold]; exact h2tsat
  have hcagr : c'.agreed = c.agreed := htk.agreed.trans h2agr
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro hft' hon'
  have hon : c.agreed.stamps = .On := by rw [← hcagr]; exact hon'
  have hncl6 : c6.state ≠ .Closed := by
    intro hcl
    have hcl' : c'.state = .Closed := by
      have ⟨_, hc6_closed, _⟩ := htail hA
      have hne_c' : c'.state ≠ .Closed := by
        cases h0 : c'.state <;> simp [HasFourTuple, h0] at hft' ⊢
      have hc'6 := hc6_closed hcl
      exact absurd (by rw [hc'6, hcl]) hne_c'
    cases h0 : c'.state <;> simp [HasFourTuple, h0] at hft' hcl'
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [h2recv]; exact env.next_lim)
    hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  obtain ⟨u, _, hc'eq⟩ := hncl_tail hncl6
  obtain ⟨hc'rec, hc'las, hc'at⟩ := htr_keep c3 c4 c5 c6 (by rw [hc5shape]) (by rw [hc5shape]; exact h2recv)
    hc6 h54.1 h54.2.1 h54.2.2 (by rw [hc'eq])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmatch0.ts_sync hft hon
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (h1 hnss)
  obtain ⟨h7a, h7b, h7c, h7d, h7e, h7f⟩ := h7 tc0 htc0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle_rcv, -, -, -, -⟩ :=
    (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hsegLen : arv.segment.segLen ≤ 65537 := by
    have h1 := hseg.text
    have h2 := hseg.text_le
    unfold Segment.segLen
    cases arv.segment.header.flags.syn <;> cases arv.segment.header.flags.fin <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hrxTsOn : rxTsOn c = true := by unfold rxTsOn; rw [hon]
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_take
    inc.agreed inc.proto (c := c) (c3 := c3) (c4 := c4) (sg := sg) (x := x) (tc := tc0)
    env.peer_syn env.paws hrxTsOn (env.ts_now.trans hrxTsOn) htc0 ⟨h7a, h7b, h7c, h7d⟩
    hseg hsyn hack hrst rfl rfl rfl rfl hin hmiss rfl env.next_lo env.next_lim env.wnd_le
    hsegLen hle_rcv h7e h7f h3rec h3las h3at h3now h3nxt (hc4a hA (by rw [h3agr]; exact hon))
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x]) t = bytesSent inc.proto t := by
    intro t
    exact TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx inc.proto x t
  rw [hproto, hagr, hctsb, hctsat, hnow']
  refine ⟨fun _ => by rw [htc']; rfl, h2, h3, fun t => by rw [hbs, hbs]; exact h4 t,
    by rw [hbs, hbs]; exact h5, fun t ht => by rw [hbs, hbs]; exact h6 t ht,
    fun tc htc => ?_⟩
  rw [htc'] at htc; obtain rfl := Option.some.inj htc
  refine ⟨by rw [hc'rec]; exact hsync'.1, by rw [hc'las]; exact hsync'.2.1,
    by rw [hc'at]; exact hsync'.2.2.1,
    by rw [hc'at, ← h4now]; exact hsync'.2.2.2,
    by rw [hc'las, h4las]; omega,
    by rw [hc'las, h4las, hedge']; exact h7f⟩

/-- `Fld.ts_sync` for a segment let through by the zero-window allowance (`rxVerd = .outsideWindow`,
RFC 9293 section 3.10.7.4 first check): the segment is processed but not taken, so neither
`note_timestamp` nor the log's R3 (RFC 7323 section 4.3) records its TSval
(`tsSync_snoc_open_untaken`); the text stage `htext_keep` keeps the timestamp fields. -/
theorem peerFin_ts_sync_outside
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .outsideWindow)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (htext_keep : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧ c6.state ≠ .Closed)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  let x := openRx c c.now.val bts arv .process ceHon q samp
  refine TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l) (nm := slotRecordId at_ c) hes ?_
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
  have hin_f : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment; rfl; simp [rxVerd, hmiss, hrej, h0] at hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  have hAf : isAcc = false := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin_f
  have hc43 : c4 = c3 := hc4b (fun hA => by rw [hAf] at hA; cases hA)
  have hc54 : c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg } :=
    hc5b (fun hA => by rw [hAf] at hA; cases hA)
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2now, -, h2agr, -, -, -, -, h2rec,
    h2las, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, -, -, -, -, -, -, -, -, -,
    h2tsat, h2tsb, -⟩ := hin2 hrange
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h5state : c5.state = c2.state := by rw [hc54, hc43, hc3eq]
  have h5recv : c5.recv = c.recv := by rw [hc54, hc43, hc3eq]; exact h2recv
  obtain ⟨h6rec, h6las, h6at, hncl6⟩ := htext_keep c5 c6 h5state h5recv hc6
  obtain ⟨-, hshape, -⟩ := htail hncl6
  have hc'rec : c'.ts_recent = c3.ts_recent := by
    rw [hshape]; change c6.ts_recent = _; rw [h6rec, hc54, hc43]
  have hc'las : c'.last_ack_sent = c3.last_ack_sent := by
    rw [hshape]; change c6.last_ack_sent = _; rw [h6las, hc54, hc43]
  have hc'at : c'.recv_cold.ts_recent_at = c3.recv_cold.ts_recent_at := by
    rw [hshape]; change c6.recv_cold.ts_recent_at = _; rw [h6at, hc54, hc43]
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [htk.send_cold]; exact h2tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [htk.send_cold]; exact h2tsat
  have hcagr : c'.agreed = c.agreed := htk.agreed.trans h2agr
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro _ hon'
  have hon : c.agreed.stamps = .On := by rw [← hcagr]; exact hon'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmatch0.ts_sync hft hon
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (h1 hnss)
  obtain ⟨h7a, h7b, h7c, h7d, h7e, h7f⟩ := h7 tc0 htc0
  have hrxTsOn : rxTsOn c = true := by unfold rxTsOn; rw [hon]
  obtain ⟨tc', htc', hsync'⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken
    inc.agreed inc.proto (c := c) (c3 := c3) (x := x) (tc := tc0)
    env.peer_syn env.paws hrxTsOn (env.ts_now.trans hrxTsOn) htc0 ⟨h7a, h7b, h7c, h7d⟩
    hrst rfl rfl hin_f hmiss rfl h3rec h3las h3at h3now
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x]) t = bytesSent inc.proto t := by
    intro t
    exact TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx inc.proto x t
  rw [hproto, hagr, hctsb, hctsat, hnow']
  refine ⟨fun _ => by rw [htc']; rfl, h2, h3, fun t => by rw [hbs, hbs]; exact h4 t,
    by rw [hbs, hbs]; exact h5, fun t ht => by rw [hbs, hbs]; exact h6 t ht,
    fun tc htc => ?_⟩
  rw [htc'] at htc; obtain rfl := Option.some.inj htc
  refine ⟨by rw [hc'rec]; exact hsync'.1, by rw [hc'las]; exact hsync'.2.1,
    by rw [hc'at]; exact hsync'.2.2.1,
    by rw [hc'at, ← h3now]; exact hsync'.2.2.2,
    by rw [hc'las, h3las]; omega,
    by rw [hc'las, h3las, hedge']; exact h7f⟩

/-- All 5 receive fields of `RowMatchesInc` for a `CloseWait` duplicate `<FIN>` (`c.recv.fin = true`). -/
theorem peerFin_closeWait_dup_recv_fields {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32) (hes : ∀ e ∈ es, ReactEntry e) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
      samp
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro x inc'
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hcw]; intro h; cases h
  obtain ⟨_, hrecv', _, hbuf', hearly', -⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hm hpass hgo hrun samp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle_rcv, -⟩ :=
    (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs1, hrs1, hrn, hrfd, -, hpf, -, hsa2, hqu⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1; obtain rfl := Option.some.inj hrs1
  have hfd : rs0.finDone = true := hrfd.trans hrfin
  have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  obtain ⟨_, -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; simp)
  have hq0 : rs0.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 env.rcv hfd
  obtain ⟨-, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs0 env.rcv hfd
      hpfs (by show ([] : List UInt32) = rs0.queued; exact hq0.symm)
  have hsa' := TcpLayerTopDataGeneralGoTextSpec.sentAcks_advance inc.agreed inc.proto x
    c.recv.next.val c.recv.next.val c.recv.edge.val env.peer_syn rfl (Nat.le_refl _) hle_rcv
    env.wnd_le hsa2
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  have hpo' : peerOctets inc.agreed (inc.proto ++ [.received x]) = peerOctets inc.agreed inc.proto := by
    unfold peerOctets; rw [hro']
  have hrfin' : c'.recv.fin = true := by rw [hrecv']; exact hrfin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    show TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt
    rw [hrecv', hearly', hproto, hagreed, o_rs, o_pfin, o_sa, hrs', hpf']
    exact ⟨rs0, rfl, hrn, hrfd, fun h => (by rw [hrfin] at h; cases h), hpf, hsa'.1, hsa'.2,
      fun y hy => hqu y hy⟩
  · intro _ _
    obtain ⟨hb1, hb2, -, hb4⟩ := hmatch0.recv_buf_bytes hft hnss
    show TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto
      (receivedStream (entries inc'.log)).length
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvBufAt
    rw [hrecv', hbuf', hproto, hagreed, hdelivered, o_rd, o_po, o_ab, hrcvd', hpo', hab']
    exact ⟨hb1, hb2, fun _ h => (by rw [hrfin] at h; cases h), hb4⟩
  · intro _ _
    have h := hmatch0.recv_early_bytes hft hnss
    show TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt at h ⊢
    rw [hrecv', hbuf', hearly', hproto, hagreed, o_ro, o_ab, hro', hab']
    exact h
  · intro _; rw [hrecv', hearly']; exact hmatch0.early_above_next hft
  · intro _ h; unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

/-- All 5 receive fields of `RowMatchesInc` for a bare in-order `<FIN>` (`sg.text = 0`,
`c'.recv.next.val = c.recv.next.val + 1`, `c'.recv.fin = true`, `c'.early.len = 0#usize`). -/
theorem peerFin_bare_recv_fields {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true)
    (hirs' : c'.recv.irs = c.recv.irs) (hedge' : c'.recv.edge = c.recv.edge)
    (hes : ∀ e ∈ es, ReactEntry e) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro x inc'
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, _, _, hnext', hrfin', hearly0, _, _, _, _, _, _, _, _,
      _, hfin_io, hrcv_at, -, -, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hroom hseg hrst hsyn
      hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  have hbuf' : c'.recv_buffer = c.recv_buffer := hbuf_k.trans hstorage.1
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs1, hrs1, hrn1, hrfd1, -, -, -, hsa2, _⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1; obtain rfl := Option.some.inj hrs1
  have hfd0 : rs0.finDone = false := hrfd1.trans hfresh
  obtain ⟨rs', hrs', hrn', hfd', hpf'⟩ := hrcv_at
  have hfin_rs' : rs'.fin = some rs0.next := by
    obtain ⟨rs2, hrs2, _, hfin2, _, _⟩ := TcpLayerTopCloseArriveFinLog.receiveState_fin hfin_io
    rw [hrs'] at hrs2; obtain rfl := Option.some.inj hrs2
    simpa [UInt32.add_zero] using hfin2
  have hq' : rs'.queued = [] := by
    have hstep : receiveState inc.agreed (inc.proto ++ [.received x]) =
        receiveStep inc.agreed (receiveState inc.agreed inc.proto) (inc.proto, .received x) := by
      unfold receiveState
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, env.rcv] at hrs'
    simp only [receiveStep, Option.map_eq_some_iff] at hrs'
    obtain ⟨q, _, hqeq⟩ := hrs'
    rw [← hqeq]; rfl
  have hsub1 : (rs'.next - rs0.next).toNat = 1 := by
    rw [hrn', hnext', hrn1]
    have h1 := TcpLayerTopDataGeneralGoAdvRow.ofNat32_lt_sub (u := c.recv.next.val)
      (v := c.recv.next.val + 1) (by omega) (by omega)
    rw [h1.2]; omega
  have hrcvd' : rcvdData inc.agreed (inc.proto ++ [.received x]) = rcvdData inc.agreed inc.proto := by
    have h1 : rcvdData inc.agreed (inc.proto ++ [.received x]) =
        rcvdData inc.agreed inc.proto +
          (match receiveState inc.agreed inc.proto, receiveState inc.agreed (inc.proto ++ [.received x]) with
           | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
           | none, some c => (c.next - (x.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
           | _, none => 0) := by
      unfold rcvdData
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rfl
    have hrs_x : receiveState inc.agreed (inc.proto ++ [.received x]) = some rs' := hrs'
    rw [h1, env.rcv, hrs_x]
    dsimp only
    rw [hsub1, hfd0, hfd', hrfin']
    simp
  have hdata_len : x.seg.data.length = 0 := by
    change arv.segment.data.length = 0
    rw [hseg.text.symm, htext0]; rfl
  have hro_stream : (recvOctets inc.agreed (inc.proto ++ [.received x])).stream =
      (recvOctets inc.agreed inc.proto).stream := by
    have hstep : recvOctets inc.agreed (inc.proto ++ [.received x]) =
        recvOctetStep inc.agreed (recvOctets inc.agreed inc.proto) (inc.proto, .received x) := by
      unfold recvOctets
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    unfold recvOctetStep
    dsimp only
    have hrs_x : receiveState inc.agreed (inc.proto ++ [.received x]) = some rs' := hrs'
    rw [hrs_x, env.rcv]
    dsimp only [Option.getD_some]
    rw [hsub1, hfin_rs']
    simp [List.range_succ]
  have hab' : acceptedBytes inc.agreed (inc.proto ++ [.received x]) =
      acceptedBytes inc.agreed inc.proto := by
    unfold acceptedBytes
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    simp [hdata_len]
  have hpo' : peerOctets inc.agreed (inc.proto ++ [.received x]) = peerOctets inc.agreed inc.proto := by
    unfold peerOctets; exact hro_stream
  have hsa' := TcpLayerTopDataGeneralGoTextSpec.sentAcks_advance inc.agreed inc.proto x
    c.recv.next.val c'.recv.next.val c.recv.edge.val env.peer_syn rfl (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega) env.wnd_le hsa2
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    show TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt
    rw [hproto, hagreed, o_rs, o_pfin, o_sa, hrs', hedge']
    exact ⟨rs', rfl, hrn', hfd', fun h => (by rw [hrfin'] at h; cases h), hpf', hsa'.1, hsa'.2,
      fun y hy => by rw [hq'] at hy; cases hy⟩
  · intro _ _
    obtain ⟨hb1, hb2, -, hb4⟩ := hmatch0.recv_buf_bytes hft hnss
    show TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto
      (receivedStream (entries inc'.log)).length
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvBufAt
    rw [hbuf', hirs', hproto, hagreed, hdelivered, o_rd, o_po, o_ab, hrcvd', hpo', hab']
    refine ⟨hb1, ?_, fun _ h => (by rw [hrfin'] at h; cases h), hb4⟩
    rw [hnext', hrfin']
    rw [hfresh] at hb2
    simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero] at hb2 ⊢
    omega
  · intro _ _
    show TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    unfold TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt
    intro k hk
    rw [hearly0] at hk; simp at hk
  · intro _ k hk
    rw [hearly0] at hk; simp at hk
  · intro _ h
    unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

/-- The small open subset of `RowMatchesInc` fields remaining after the unified open-data
peer-`<FIN>` `ProcRowOk` assembler (`peerFin_procRowOk_of_open`). Every other field of
`ProcRowOk` (all 34 outer fields + 49/59 `RowMatchesInc` fields, including `no_pending_obl`
and `ts_sync`) is discharged once and for all. -/
structure PeerFinOpenFields {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  cong_sync : Fld.cong_sync.holds lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds lwB lwE l nm row inc
  owed_sync : Fld.owed_sync.holds lwB lwE l nm row inc
  urgent_sync : Fld.urgent_sync.holds lwB lwE l nm row inc
  alive_sync : Fld.alive_sync.holds lwB lwE l nm row inc
  retrans_sync : Fld.retrans_sync.holds lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds lwB lwE l nm row inc
  retrans_timer_ge_lastSend : Fld.retrans_timer_ge_lastSend.holds lwB lwE l nm row inc
  last_send_rto : Fld.last_send_rto.holds lwB lwE l nm row inc
  karn_sync : Fld.karn_sync.holds lwB lwE l nm row inc

private theorem peerFin_sent_before_go {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {net : Network} {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {ack : U64} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hak : ack.val ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hi1 := congrArg UScalar.val hiss'
  have hm1 := congrArg UScalar.val hmax'
  have hfl := env.flight_le
  have hiu := env.iss_le_una
  have hum := env.una_le_max
  have hend := TcpLayerTopCloseArriveClosingGoRest.close_buf_end huna' hlen' hi1 hiu hak
    hmax_far hsmb hfinpos
  have hstart : textStart c ≤ textStart c' := by
    unfold textStart; rw [huna', hi1]; split <;> omega
  have hua : c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c.send.max.val := by
    rw [huna']; split <;> omega
  have hissS := (hmatch0.snd_sync hft hiss_max).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hissS; cases hissS
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hiss_max' : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact hiss_max
  obtain ⟨-, sUna, -⟩ := hsnd hft' hiss_max'
  rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes] at sUna
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hafter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    rw [← hp1]; exact sUna
  have hws0 := cwndOnly_proj hes
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (UInt32.ofNat y)) _ _ hws0
  have hts' : c'.send.una.val ≤ textStart c' := by unfold textStart; omega
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val env.snd_una hafter hua.1 (by omega) y
      (by omega) hhi2, hmax']
  by_cases old : y < c.send.una.val + 2147483648
  · have hend' : y < textStart c + c.send_buffer.len.val := by
      rcases hend with h | h <;> omega
    exact hmatch0.sent_before hft y (by omega) (Nat.lt_min.mpr ⟨hend', old⟩)
  · rw [TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream
      env.snd_una (by omega) (by omega), decide_eq_false (by omega)]

/-- Shared `written_eq`, `send_buf_bytes`, and `sent_before` across any open-data peer-`<FIN>`
transition with `FinTailKeep c2 c'`. -/
theorem peerFin_send_buf_and_sent_before {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c') (hfin' : c'.send.fin = c.send.fin)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es))) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.written_eq.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.send_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.sent_before.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    c'.congestion.repair = c.congestion.repair := by
  intro inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hst6 := open_data_state6 hst
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos,
    -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast hmatch0
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -, _, _, hrepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  have hiss' : c'.send.iss = c.send.iss := by rw [htk.send]; exact h2iss
  have hmax' : c'.send.max = c.send.max := by rw [htk.send]; exact h2max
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
    · have h := (hadvbuf hadv).1; simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]; rw [hnoadv hadv]
  have hbytes : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt (bufLaw laws) c'.send_buffer k =
        ringByteAt (bufLaw laws) c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
              c.send_buffer.len.val else 0) := by
    rw [htk.send_buffer]; intro j hj
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨hl, hb⟩ := hadvbuf hadv; rw [hb j hj]; simp only [hadv, ↓reduceIte]; congr 1
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at hl ⊢ <;> omega
    · simp only [hadv, ↓reduceIte, Nat.add_zero]; rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hmatch0 hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hmax' huna' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hmatch0 hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hfin' huna' hlen' hbytes,
    peerFin_sent_before_go htr env hmatch0 hft hiss_max hsmb hfinpos hrange.2 hiss' hmax'
      huna' hlen' hes hsnd, by rw [htk.congestion]; exact hrepair⟩

theorem burstEs_react {t : Nat} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)} (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ e ∈ burstEs t optRtt optUrg optCong emitCwndRed ++ rs, ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · unfold burstEs at h1
    simp only [List.mem_append] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · cases optRtt with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some rv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inl ⟨t, rv, h1⟩
    · cases optUrg with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inr (Or.inl ⟨t, n, h1⟩)
    · cases optCong with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some cv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        exact Or.inr (Or.inr (Or.inl ⟨t, cv, h1⟩))
    · cases emitCwndRed with
      | false => simp [TcpLayerTopDataProcBurst.optCwnd] at h1
      | true =>
        simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at h1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h1⟩)))
  · exact (hrs e h2).1.elim
      (fun h => Or.inl h)
      (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem burstEs_nortt {t : Nat} {optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)} (hrs_nortt : ∀ e ∈ rs, e.isRtt = false) :
    ∀ e ∈ burstEs t none optUrg optCong emitCwndRed ++ rs, e.isRtt = false := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · unfold burstEs at h1
    simp only [List.mem_append] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · simp [TcpLayerTopDataProcBurst.optEntry] at h1
    · cases optUrg with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        rw [h1]; rfl
    · cases optCong with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h1
      | some cv =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h1
        rw [h1]; rfl
    · cases emitCwndRed with
      | false => simp [TcpLayerTopDataProcBurst.optCwnd] at h1
      | true =>
        simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at h1
        rw [h1]; rfl
  · exact hrs_nortt e h2

/-- The congestion records of a receive's burst: the one of `optCong`, if any. -/
theorem burstEs_filter_congestion (t : Nat) (optRtt optUrg : Option Nat)
    (optCong : Option CongestionVars) (emit : Bool) :
    (burstEs t optRtt optUrg optCong emit).filter Entry.isCongestion =
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion t) := by
  cases optRtt <;> cases optUrg <;> cases optCong <;> cases emit <;> rfl

/-- A burst followed by reactions records at most one congestion state when either
carries none and the other at most one. -/
theorem burst_single {t : Nat} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emit : Bool} {rs : List (Entry Msg)}
    (h : (optCong = none ∧ (rs.filter Entry.isCongestion).length ≤ 1) ∨
      rs.filter Entry.isCongestion = []) :
    ((burstEs t optRtt optUrg optCong emit ++ rs).filter Entry.isCongestion).length ≤ 1 := by
  rw [List.filter_append, List.length_append, burstEs_filter_congestion]
  rcases h with ⟨rfl, h⟩ | h
  · simpa [TcpLayerTopDataProcBurst.optEntry] using h
  · rw [h]
    cases optCong <;> simp [TcpLayerTopDataProcBurst.optEntry]

/-- The ECN window cut's entry records no congestion state. -/
theorem optCwnd_filter_congestion (b : Bool) (t : Nat) :
    (TcpLayerTopDataProcBurst.optCwnd (Message := Msg) b t).filter Entry.isCongestion = [] := by
  cases b <;> rfl

/-- The quiet reaction records at most one congestion state. -/
theorem quietReaction_single (c c' : conn.Conn Bf Rn) (t : Nat) (r : Bool) :
    ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t r).filter
      Entry.isCongestion).length ≤ 1 := by
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
  split
  · simp
  · cases r <;> exact Nat.le_of_eq rfl

/-- **`RowMatchesInc.cubic_sync` after a peer-`<FIN>` arrival** (`peerFin_rowMatchesInc`): the
ACK check (`arrive_ack_with`, `.Go`) leaves the CUBIC state of the row `c2`, which the FIN tail
keeps (`FinTailKeep`). An advancing ACK keeps the epoch and cwnd or makes the call
`cubic_new_ack` (`adv_active_epoch`, `rowCubicSync_ca_ack`); a same or older ACK keeps the
epoch, cwnd and recovery (`same_or_older_ack_epoch`). The log's W_est bound survives the
reaction, which records at most one congestion state (`cubic_bounds_close_reaction`). At
SND.UNA = ISS an active epoch after the arrival means TIME-WAIT (`synEpoch`), where the clause
says nothing. The same route as `close_go_cubic_sync`. -/
theorem peerFin_cubic_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : IsOpenDataState c.state)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hsyn : x.seg.header.flags.syn = false)
    (hset' : c'.settings = c.settings) (hiss' : c'.send.iss = c.send.iss)
    (hmax' : c'.send.max = c.send.max) (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      (es.filter Entry.isCongestion).length ≤ 1)
    (saved : established inc.agreed inc.proto = true → c.congestion.recovery = .Fast →
      c.send_cold.loss_flight.val ≤ 1073741821)
    (hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (recorded : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)))
    (synEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro four' live' active
  have four : HasFourTuple c.state := open_data_has_four_tuple hst
  have stateOpen := open_data_state6 hst
  have live : c.state ≠ .TimeWait := by
    rcases stateOpen with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases stateOpen with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  have issued : c.send.iss.val < c.send.una.val := by
    apply Nat.lt_of_le_of_ne env.iss_le_una
    intro same
    exact live' (synEpoch (UScalar.eq_of_val_eq same.symm) active)
  have oldIssMax := issued.trans_le env.una_le_max
  have cc : c'.cc = c2.cc := htk.cc
  have congestionEq : c'.congestion = c2.congestion := htk.congestion
  have c2Active : c2.cc.cubic.epoch_active = true := by rwa [cc] at active
  have algorithm : c'.settings.algorithm = c.settings.algorithm := by rw [hset']
  have oldEstablished : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (matched.snd_sync four oldIssMax).2.2.2.1, decide_eq_true issued]
    rfl
  have newIssMax : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact oldIssMax
  have newIssued : c'.send.iss.val < c'.send.una.val := by
    rw [hiss']; exact issued.trans_le huna_ge
  have snd := hsnd four' newIssMax
  have sameSnd := TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reactions
  have unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have read := snd.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at read
    exact read
  have synAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have read := snd.2.2.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil,
      decide_eq_true newIssued] at read
    exact read
  have establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true := by
    obtain ⟨peer, _⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
    unfold established
    rw [peer, env.peer_syn, synAcked]
    rfl
  let inc' := procInc inc (Entry.received x m :: es)
  have log : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    dsimp only [inc']
    rw [procInc_entries]
    simp
  have established' : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ reactions
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  obtain ⟨⟨prior, priorRecord, priorCwnd, priorThreshold, priorMss⟩, _, _, _, _, fastIff, _⟩ :=
    matched.cong_sync four oldEstablished
  obtain ⟨⟨final, finalRecord, finalCwnd, _, _⟩, _⟩ := recorded four' established'
  have baseRecord : congestionNow (entries inc.log ++ [Entry.received x m]) = some prior := by
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact priorRecord
  have tail (cw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val) :
      (cubicCaBounds inc.agreed (entries inc.log ++ [Entry.received x m])).2 ≤
        (cubicCaBounds inc.agreed (entries inc'.log)).2 := by
    have noDrop : prior.cwnd ≤ final.cwnd := by rwa [priorCwnd, finalCwnd]
    rw [log] at finalRecord ⊢
    exact (congrArg Prod.snd
      (TcpLayerTopCloseArriveClosingGoRest.cubic_bounds_close_reaction _ _ _ _ _ baseRecord
        finalRecord noDrop reactions (single issued active))).ge
  have old (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast :=
    ⟨(matched.cubic_sync four live epoch).2.1, (matched.cubic_sync four live epoch).2.2.1⟩
  have keepEpoch (epoch : c2.cc.cubic = c.cc.cubic)
      (window : c2.congestion.cwnd = c.congestion.cwnd) (notFast : c2.congestion.recovery ≠ .Fast) :
      rowCubicSync c' inc' := by
    have cc' := (congrArg (·.cubic) cc).trans epoch
    have cw' := (congrArg (·.cwnd) congestionEq).trans window
    apply TcpLayerTopCubicSync.rowCubicSync_keep matched.cubic_sync cc' (fun _ => four)
      (fun _ => live)
    intro _ _
    refine ⟨established', algorithm, by rwa [congestionEq], hiss', huna_ge, by rw [cw'], ?_⟩
    exact (TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ x m).trans
      (tail (by rw [cw']))
  obtain ⟨ack, lifted, low, within⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  by_cases advances : c.send.una.val < ack.val
  · have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hs0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
    rw [lifted] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    have una2 : c2.send.una = ack := by
      rw [(hi0 ⟨low, within⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [advances]
    have unaC : c'.send.una = ack := by
      rw [show c'.send = c2.send from htk.send]; exact una2
    have sum (fast : c.congestion.recovery = .Fast) :
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      have maximum := env.max_lim
      rw [limit] at maximum
      have bounded := saved oldEstablished fast
      omega
    obtain ⟨nonFast, quiet, kept | ⟨count, cubic, bounded, ack', rtt, now, app, call⟩⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_active_epoch (runsLaw laws) env.sacked
        (env.una_le_max.trans_lt env.max_lim) env.cong notSynReceived live env.next_lim
        env.send_shift issued hgo lifted advances within env.cold old sum c2Active
    · exact keepEpoch kept.1 kept.2 quiet four' live' active
    · have noLoss := fun h => nonFast (fastIff.mpr h)
      have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
        cases h : inRecovery inc.agreed (entries inc.log)
        · rfl
        · exact (noLoss (Or.inl h)).elim
      have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact (noLoss (Or.inr (by rw [h]; rfl))).elim
      have enabled := matched.settings_sync.2.1
      rw [cubic] at enabled
      have acknowledged : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
        rw [unaRx, env.snd_una, unaC]
        exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le
          (by have := env.flight_le; omega)
      have newAck : acksNew inc.agreed inc.proto x = true := by
        unfold acksNew
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        simp only [TcpProtoSpec.Before.lt32, acknowledged, Bool.and_eq_true, decide_eq_true_eq]
        have := env.flight_le
        constructor <;> omega
      have native : congestion.cubic_new_ack c.congestion c.cc.cubic count ack' rtt now app =
          ok (c'.congestion, c'.cc.cubic) := by rw [congestionEq, cc]; exact call
      have grows := TcpLayerCubic.cubic_new_ack_active_window_mono _ _ _ _ _ _ _ _ _
        native nonFast active
      have countLog : count.val ≤ ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat := acknowledged.symm ▸ bounded
      have afterIss : c.send.iss.val + 1 < c'.send.una.val := by rw [unaC]; omega
      have sync := TcpLayerTopCubicSync.rowCubicSync_ca_ack (inc' := inc') (es := [])
        (m := m) matched.cubic_sync four live nonFast priorRecord priorCwnd priorThreshold priorMss
        enabled cubic newAck noRecovery noEpisode (by simp) native countLog rfl (tail grows)
        established' algorithm hiss' afterIss
      exact sync four' live' active
  · obtain ⟨epoch, window, recovery⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched stateOpen issued
        hgo lifted (Nat.le_of_not_gt advances) c2Active
    rw [epoch] at c2Active
    exact keepEpoch epoch window (by rw [recovery]; exact (old c2Active).2) four' live' active

/-- The row parts a peer-`<FIN>` arrival may change (`peerFin_rowMatchesInc`): every
part but the clock (kept), the send FIN, ISS and SND.MAX, the Agreed, the ends and
the user settings. -/
def peerFinChanged : List TcpLayerTopFrame.Part :=
  [.state, .bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext,
    .sendWindow, .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs,
    .recvFin, .recvBuffer, .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs,
    .recvColdFin, .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent,
    .lastAckSent, .ackOwed, .retransState, .congestion, .cubic, .repair, .timersAck,
    .timersRetransmit, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed,
    .probeAnswered, .outstandingSince, .rtt, .karn, .crossing]

/-- The groups of log observers a peer-`<FIN>` arrival keeps: the record names and
the bytes sent (an arrival and its reactions send nothing). -/
def peerFinKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

/-- **Unified `RowMatchesInc` assembler for open-data peer-`<FIN>` arrivals** (`CloseWait`
duplicate `<FIN>` or bare in-order `<FIN>` on `Established`/`FinWait1`/`FinWait2`):
discharges 49 of the 59 fields of `RowMatchesInc` directly (including `no_pending_obl`
from `AdvReactionOk` + `ReactionStep` via `go_slice_trace_open_compatible` and `ts_sync`),
taking only `PeerFinOpenFields` (the 10 remaining slice-specific fields). -/
theorem peerFin_rowMatchesInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h_ev)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (htimer_ack' : c'.state ≠ .TimeWait →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  intro x es
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnsr' : c'.state ≠ .SynReceived := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hes : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt optUrg optCong emitCwndRed (fun e h => (hrs e h).1)
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries (procInc inc (Entry.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by rw [procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := env.phase
  have hph1 := TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized inc.agreed inc.proto x hsyn hphase
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
  -- The zero-window allowance (`outsideWindow`) owes one more reply, the ACK of RCV.NXT;
  -- no reset is owed either way.
  obtain ⟨hended, hawaiting, hno_rst⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      ∀ o, Reply.rst o ∉ owedReplies inc.agreed (inc.proto ++ [.received x]) := by
    rcases hverd with hv | hv
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .accept; exact hv) hphase hmatch0.not_ended
      exact ⟨h1, h2, by rw [h4]; exact hmatch0.no_owed_rst⟩
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside inc.agreed
        inc.proto x rfl (by show rxVerd c arv.segment = .outsideWindow; exact hv) hphase
        hmatch0.not_ended
      refine ⟨h1, h2, fun o ho => ?_⟩
      rw [h4, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · cases ho
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoLog.go_log (row' := c') (es := Entry.received x m :: es) hmatch0
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' hnag' (by rw [hset']) (by rw [hset']) hutm' hkam' (by rw [hset'])
      htos' hhop' hop' (by rw [hagr']) hfin'
  -- Discharge `no_pending_obl` directly from `go_slice_trace_open_compatible` + `hstep`!
  have hnpo : Fld.no_pending_obl.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
      TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
        hrecv rfl hdisc (by rcases hverd with hv | hv <;> rw [hv] <;> intro h <;> cases h) hrst hsyn hack ce
        hce hce_back (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) [] samp
        (hactOk _ _ _) hrq hsamp
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hla_true
      have h0 := (hmatch0.state_sync hft).2.2.1
      rcases (open_data_state6 hst) with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · rw [h1] at h0; rw [hla_true] at h0; cases h0
      · simp [IsOpenDataState, h1] at hst
      · simp [IsOpenDataState, h1] at hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x := by constructor <;> intro h <;> cases h
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := x) hR hmatch0.in_names hmem
      ⟨hdst, hsrc⟩
    have hlocal := hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
    obtain ⟨htr_b, hnpo_b⟩ := go_slice_trace_open_compatible config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) env hmatch0 hcompat hla htr0 hrecvx rfl hsyn hchallenge
      hurg_ok hurg_new hports htime hlocal hret hreact
    have htr_full := hstep htr_b hnpo_b
    change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log) inc.start.isReopened
    rw [procInc_entries]
    simpa only [es, x, openRx, List.cons_append, List.append_assoc] using htr_full.2
  -- Send-buffer & `sent_before` fields
  obtain ⟨wf1, wf2, sb, hrepair⟩ := peerFin_send_buf_and_sent_before hR hRows hslot hst hcs_nm hmatch0
    env hgo htk hfin' hes hsnd
  -- `state_sync` transported across `proj es`
  have hst_sync' : Fld.state_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _
    rw [hproto, hagreed]
    have htw_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (timeWait inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hcl_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (closing inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hla_cw := TcpLayerTopDataGeneralGoAdvRow.cwnd_list (lastAck inc.agreed)
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    have hfa_cw : ourFinAcked inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ourFinAcked inc.agreed (inc.proto ++ [.received x]) := by
      unfold ourFinAcked
      rw [TcpLayerTopDataGeneralGoAdvRow.ourFinSeq_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    rw [htw_cw, hcl_cw, hla_cw, hfa_cw]
    exact hstate_sync
  -- `crossing_offers`
  have hco' : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _ hne hc hu
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at hc
    have hc_set : crossingOptionsSettled (inc.proto ++ [.received x] ++ proj es) =
        crossingOptionsSettled (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_cwnd _ _ hws
    rw [hproto, hc_set] at hu
    have hu0 : crossingOptionsSettled inc.proto = false := by
      cases h0 : crossingOptionsSettled inc.proto with
      | false => rfl
      | true =>
        rw [TcpLayerTopCloseArriveClosingGoRest.crossingOptionsSettled_mono_rx inc.agreed inc.proto x hsyn h0] at hu
        cases hu
    have hne0 : established inc.agreed inc.proto = false := by
      cases h0 : established inc.agreed inc.proto with
      | false => rfl
      | true =>
        have hcontra := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 h0 hc
        rw [hu0] at hcontra; cases hcontra
    obtain ⟨h1, h2⟩ := hmatch0.crossing_offers hft hne0 hc hu0
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, o_pss, hours, hpeer_syns, hagr']
    exact ⟨h1, h2⟩
  -- `settings_reads`
  have hsr' : Fld.settings_reads.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.settings_reads
      (fun e he => by
        rcases hes e he with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;>
          rw [h0] <;> rfl)
      hset'
  have hoff : ∀ f : Fld, f.offIn c'.state = true →
      f.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := fun f h => f.off_holds h
  have hb := TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot
  have hrow : ∀ p, p ∉ peerFinChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hnow', hfin', hiss', hmax', hagr', hends', hnag',
          hop', htos', hhop', hkam', hutm', hset', Nat.le_refl, and_self]
  have hlog : ∀ o ∈ peerFinKept, o.Kept (slotRecordId at_ c) l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [peerFinKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
  have hrest : ∀ f : Fld, f.Touched peerFinChanged peerFinKept = true →
      f.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := by
    frame_rest
    case not_ended =>
      change ended (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]; exact hended
    case not_awaiting_rst =>
      change awaitingRstClose (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]; exact hawaiting
    case not_pending_abort =>
      change pendingAbort (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = false
      rw [hproto, hagreed]; exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
    case no_abort_call => exact g_abort
    case no_owed_rst =>
      change ∀ o, Reply.rst o ∉ owedReplies (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
      exact hno_rst
    case no_pending_obl => exact hnpo
    case pair_eq => intro _; rw [hends']; exact hmatch0.pair_eq hft
    case phase_eq =>
      change phase (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = rowPhase c'
      rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
      unfold rowPhase; rcases hst'3 with h0 | h0 | h0 <;> rw [h0]
    case listening_eq =>
      change listening (entries (procInc inc (Entry.received x m :: es)).log) =
        (match c'.state with | .Listen => true | _ => false)
      have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
        tcpEndpointConfig (entries inc.log) x m rfl hsyn hmatch0.not_ended).2.2.2.2.2.2.2.2.2.1
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hmatch0.listening_eq]
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · rw [h0]; rcases hst'3 with h1 | h1 | h1 <;> rw [h1]
      · simp [IsOpenDataState, h0] at hst
      · simp [IsOpenDataState, h0] at hst
    case listen_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_sent_syns => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_passive => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_reopened => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_not_resumed => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_listen_carried => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_recv_crossing_offer => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case agreed_scaling_sync =>
      intro _ _; rw [hagr', hproto, o_pss, hpeer_syns]; exact hmatch0.agreed_scaling_sync hft hnss
    case agreed_sack_sync =>
      intro _ _ _
      rw [hagr', hproto,
        TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
          (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hpeer1, hours]
      exact hmatch0.agreed_sack_sync hft hnss (open_data_state_ne hst).2.1
    case repair_sack_sync =>
      intro _
      rw [hrepair, hagr']
      exact hmatch0.repair_sack_sync hft
    case live_sync =>
      intro _
      refine ⟨?_, fun h => absurd h hnss'⟩
      change connectionLive inc.agreed (entries (procInc inc (Entry.received x m :: es)).log)
        inc.start.isReopened = true
      rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes,
        TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
          x m inc.start.isReopened rfl hphase hph1 hmatch0.not_ended]
      exact (hmatch0.live_sync hft).1
    case state_sync => exact hst_sync'
    case fin_called_iff => intro _; exact g_closecall
    case fin_in_closing =>
      intro hcl
      rcases hcl with h0 | h0 | h0 | h0 | h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · exact hclosing_fin h0
      · rcases hst'3 with h1 | h1 | h1 <;> rw [h1] at h0 <;> cases h0
      · have hof := hmatch0.fin_sent_iff hft
        cases hf : c.send.fin with
        | None =>
          exfalso
          have hst_tw := (hst_sync' hft').1
          rw [h0] at hst_tw
          have hofa : ourFinAcked inc.agreed (procInc inc (Entry.received x m :: es)).proto = true := by
            unfold timeWait at hst_tw
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hst_tw).1).2
          unfold ourFinAcked at hofa
          rw [hproto, o_fin, hof.2 (Or.inl hf)] at hofa; cases hofa
        | Queued => rw [hfin', hf]; intro hc; cases hc
        | Sent _ => rw [hfin', hf]; intro hc; cases hc
    case fin_sent_iff => intro _; rw [hfin', hproto, o_fin]; exact hmatch0.fin_sent_iff hft
    case snd_sync => exact hsnd
    case unsent_syn_no_syns =>
      intro _ h
      exfalso
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      have hlt := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
        (open_data_state6 hst) hlast hmatch0
      have h1 := congrArg UScalar.val hmax'; have h2 := congrArg UScalar.val hiss'; omega
    case rcv_sync => exact hrecv_fields.1
    case rx_ack_window_sync =>
      exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes rfl hack hhas' hlastw' hseg.window
    case rx_urgent_sync => intro _ _ h; rw [hrfin'] at h; cases h
    case agreed_sync =>
      intro _ _
      rw [hagr', hends', hagreed, hproto]
      obtain ⟨hmss, hrcv, hsnd0, hts, hpaws, -⟩ := hmatch0.agreed_sync hft hnss
      -- An established log with crossed SYNs has processed the ACK of our SYN
      -- (`crossingAckSeen_of_established`, RFC 9293 section 3.10.7.4), so its options are settled.
      refine ⟨hmss, hrcv, hsnd0, hts, hpaws, fun hest' hc => ?_⟩
      unfold crossingOptionsSettled
      rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
      rfl
    case our_syns_ws =>
      change crossingSyns (procInc inc (Entry.received x m :: es)).proto = false → _
      rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
      exact hmatch0.our_syns_ws
    case ts_sync => exact hts_sync
    case settings_sync => exact g_settings
    case cong_sync => exact openF.cong_sync
    case cubic_sync =>
      exact peerFin_cubic_sync env hmatch0 hst hgo htk hsyn hset' hiss' hmax' huna_ge hes hsingle
        (fun est fast => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm
          hmatch0 hft est fast)
        hsnd openF.cong_sync hsynEpoch
    case ecn_sync => exact openF.ecn_sync
    case owed_sync => exact openF.owed_sync
    case receive_mss_ok => intro _; exact g_mss
    case path_room =>
      intro e he t n hmtu
      rw [hproto] at he
      rcases List.mem_append.mp he with hn | hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact hmatch0.path_room e hn t n hmtu
        · rw [List.mem_singleton] at hn; subst e; rcases hmtu with hm' | hm' <;> cases hm'
      · obtain ⟨t', rfl⟩ := hws e hn; rcases hmtu with hm' | hm' <;> cases hm'
    case syn_unacked_no_text => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case syn_ack_peer_sync => exact hoff _ (by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> rfl)
    case ecn_setup_syn_ack =>
      intro _ _ hui
      rw [hproto, o_pss, hpeer_syns]
      have hui0 : c.send.una = c.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 := congrArg UScalar.val hui; have h2 := congrArg UScalar.val hiss'
        have := env.iss_le_una; omega
      exact hmatch0.ecn_setup_syn_ack hft (by rwa [← hagr']) hui0
    case urgent_sync => exact openF.urgent_sync
    case alive_sync => exact openF.alive_sync
    case ack_allowance_sync =>
      exact TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hmatch0 hft hnss hws
        hproto rfl rfl hunack'.2
    case ack_timer_unacked =>
      intro _ _ hne
      by_cases htw : c'.state = .TimeWait
      · exact absurd (htw_ack' htw) hne
      · rcases htimer_ack' htw with hsame | hpos
        · rw [hsame] at hne
          exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
        · exact hpos
    case syn_probe_unanswered => intro _ hui; exact hprobe_syn hui
    case tw_una_max => exact fun htw => ⟨htw_um' htw, htw_kao' htw⟩
    case tw_retransmit_clear => exact htw_rt'
    case settings_reads => exact hsr'
    case retrans_sync => exact openF.retrans_sync
    case rto_sync => exact openF.rto_sync
    case retrans_timer_ge_lastSend => exact openF.retrans_timer_ge_lastSend
    case last_send_rto => exact openF.last_send_rto
    case karn_sync => exact openF.karn_sync
    case sent_before => exact sb
    case written_eq => exact wf1
    case send_buf_bytes => exact wf2
    case recv_buf_bytes => exact hrecv_fields.2.1
    case recv_early_bytes => exact hrecv_fields.2.2.1
    case early_above_next => exact hrecv_fields.2.2.2.1
    case kept_fin_backed => exact hrecv_fields.2.2.2.2
    case rx_urgent_floor => intro _ _ h; rw [hrfin'] at h; cases h
    case crossing_offers => exact hco'
  exact TcpLayerTopFrame.rowMatchesInc_frame hmatch0 hb peerFinChanged hrow peerFinKept hlog hrest

theorem peerFin_ecn_hold_clock {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (hnow' : c'.now = c.now) (hrhi : c'.rtt.rto.val ≤ 60000)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    EcnHoldClock c' s'.clock := by
  by_cases htw : c'.state = .TimeWait
  · exact EcnHoldClock.of_time_wait htw
  · have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have hntw0 : c.state ≠ .TimeWait := by
      intro waiting
      exact (show IsOpenDataState .TimeWait from waiting ▸ hst)
    have o_rhi : c.rtt.rto.val ≤ 60000 :=
      ((hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨ack, step', c2', hstep', hlift', hout, hin2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      by_contra hn; cases (hout (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnow2, -⟩ := hin2 hrange
    obtain ⟨_, hst2, -⟩ := open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift' hrange hgo
    have hc2_ne : c2.state ≠ .Closed ∧ c2.state ≠ .TimeWait := by
      rcases TcpLayerTopDataArriveDueKeep.open_cases hst with h0 | h0 | h0 | h0 <;> rw [h0] at hst2
      · simp [hst2]
      · have finWait (acked : Prop) [Decidable acked] :
            (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .Closed ∧
            (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .TimeWait := by
          by_cases h : acked <;> simp [h]
        rw [hst2]
        exact finWait _
      · simp [hst2]
      · simp [hst2]
    obtain ⟨step2, c2'', hstep2, hold2⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrange env.state env.cold env.send_buf
        env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hstep2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep2)
    have hsource : TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
      have actual := hold2 hc2_ne.1 hc2_ne.2
      unfold TcpLayerTopCloseArriveAckSpec.AckHoldSource
      rw [htk.rtt, hnow'.trans hnow2.symm, hrt_eq htw, hecn_hold htw]
      exact actual
    exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host hsource hHoldClock hft hntw0 o_rhi hrhi
      hclk hnow_le (by rw [hnow']; exact hnow_le)

/-- **The retransmission timer of the processed open-data row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1: while data is outstanding the timer runs),
outside TIME-WAIT. On an ACK of new data short of SND.MAX the ACK check leaves the timer armed
(`AckRtoArmed`, RFC 6298 section 5.3), which the host clock reads through the old row's
`EcnHoldClock` (`ack_rto_armed_at_host`). On an ACK of nothing new SND.UNA and SND.MAX are the
old row's, whose `DueInv` clause gives a running timer, the clock past the RTO or a queued FIN;
the ACK check keeps the timer or arms it at now plus the RTO (`handle_ece`, RFC 3168 section
6.1.2), keeps the estimator and the FIN, and never clears the timer hold (`same_ack_ecn_walk`,
`same_ack_handle_ece`, `duplicate_ecn`). The receive tail keeps the timer, the estimator, the
hold and the send record, and raises `owes`. -/
theorem peerFin_retransmit_armed {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (howes' : c'.owes = true)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c') := by
  intro hntw hlt
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw0 : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnl : c.state ≠ .Listen := (open_data_state_ne hst).2.2.1
  have hcl : c.state ≠ .Closing := fun h => by simp [IsOpenDataState, h] at hst
  have hla : c.state ≠ .LastAck := fun h => by simp [IsOpenDataState, h] at hst
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have o_rhi : c.rtt.rto.val ≤ 60000 :=
    ((hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, step', c2', hstep', hlift', hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, a_max, -, -, -, a_now, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfa⟩ := hin2 hrange
  obtain ⟨_, hst2, -⟩ := open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift' hrange hgo
  have hc2_ne : c2.state ≠ .Closed ∧ c2.state ≠ .TimeWait := by
    rcases TcpLayerTopDataArriveDueKeep.open_cases hst with h0 | h0 | h0 | h0 <;> rw [h0] at hst2
    · simp [hst2]
    · have finWait (acked : Prop) [Decidable acked] :
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .Closed ∧
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .TimeWait := by
        by_cases h : acked <;> simp [h]
      rw [hst2]
      exact finWait _
    · simp [hst2]
    · simp [hst2]
  have k_send : c'.send = c2.send := htk.send
  have k_rtt : c'.rtt = c2.rtt := htk.rtt
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := hrt_eq hntw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := hecn_hold hntw
  have hready' : RowReadyOrDeferred c' := Or.inl howes'
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax hc2_ne.1 hc2_ne.2)
        hHoldClock hft hntw0 o_rhi hclk hnow_le (by rw [a_now]; exact hnow_le) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (Or.inl (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    have e_una : c'.send.una = c.send.una := by rw [k_send, a_una]; simp [hadv]
    have e_max : c'.send.max = c.send.max := by rw [k_send]; exact a_max
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    -- SND.UNA does not move, so the FIN is kept in every state
    have hfin2 : c2.send.fin = c.send.fin := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa.1 h).2.2.2.2.2.1) (fun h => ?_)
      by_cases hfw1 : c.state = .FinWait1
      · exact ((hfa.2 h).1 hfw1).2.2.2.2.2.2.1
      · exact ((hfa.2 h).2.2.2 hfw1 hcl hla).2.2.2.2.2.1
    -- the estimator kept, the timer kept or armed at now plus the RTO
    have hkr : c2.rtt = c.rtt ∧ (c2.timers.retransmit = c.timers.retransmit ∨
        c2.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) := by
      by_cases hfw1 : c.state = .FinWait1
      · obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrange env.state env.cold
            env.send_buf env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim
            env.send_shift env.cong env.rtt_valid env.rtt_bounded hfl'
        rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
        have hcr : c2.rtt = r.rtt ∧ c2.timers.retransmit = r.timers.retransmit := by
          refine bool_cases (b := match c.send.fin with
            | .Sent at' =>
              decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
            | _ => false) (fun h => by rw [(r_after.1 h).2]; exact ⟨rfl, rfl⟩) (fun h => ?_)
          obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h hfw1
          cases hri : r.idle with
          | Off => rw [hfw_off hri]; exact ⟨rfl, rfl⟩
          | On =>
            obtain ⟨idl, w, e, -, -⟩ := hfw_on hri
            rw [e]; exact ⟨rfl, rfl⟩
        exact ⟨hcr.1.trans hrtt, by rw [hcr.2]; exact hrt⟩
      · obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := hsame hfw1 hcl hla hrange hadv
        exact ⟨hrtt, hrt⟩
    -- the timer hold is never cleared
    have hkeep : c.ecn.timer_hold = true → c2.ecn.timer_hold = true := by
      intro hh
      obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, -,
          hecev, hcall, hskip, hframe, -, -, -, -, -, hdup0, hnodup0, hk30, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk (runsLaw laws) env.sacked
          huna_lim env.cong env.state hgo hlift' hle
      have hk3 := (hk30.imp_left (Or.imp_left And.left)).resolve_right (fun h => hc2_ne.2 h.2)
      obtain ⟨fmss, -, -, -, -, -, -⟩ := hframe
      obtain ⟨-, -, -, c24, -, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (sg := sg) e1ecn e1tim e1cong
          e1una e1max e1fin e1now e1rtt hecev hcall hskip
      have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
      have h32 : s3.ecn.timer_hold = s2.ecn.timer_hold := by
        by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧
            ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
        · exact (TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 (hdup0 hB.1 hB.2)).2.1
        · have e3 := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
          rw [e3]
      have hc3 : c2.ecn.timer_hold = s3.ecn.timer_hold := by
        rcases hk3 with k | k
        · rw [k.1]
        · rw [k.1]
          unfold TcpLayerArrive.sackEntryEcn
          split <;> rfl
      rw [hc3, h32]
      exact c24 hh
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans hkr.1
    have e_fin : c'.send.fin = c.send.fin := by rw [k_send]; exact hfin2
    have e_hold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun h => by
      rw [k_hold]; exact hkeep h
    rcases hkr.2 with hk | hk
    · rcases hDue.unacked_retransmit_armed at_ c inc hact hlt0 with h | h | h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [e_rtt]) e_hold hclk))
      · exact Or.inr (Or.inr ⟨by rw [e_fin]; exact h.1, hready'⟩)
      · exact absurd h hnl
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [e_rtt]; omega)))

/-- The four facts about the receive ring that `peerFin_procRowOk_of_match`
reads (the window shift, the ring's well-formedness, its capacity, and the
open window inside the free room), for a row whose ring is the old row's and
whose RCV.NXT did not move back. -/
theorem peerFin_ring_of_eq {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hbuf : c'.recv_buffer = c.recv_buffer) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val) :
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  obtain ⟨w_rr, -, w_rc, -, -, -, -, -, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hbuf]; exact hRows.rx_shift_eq at_ c hslot, by rw [hbuf]; exact w_rr,
    by rw [hbuf]; exact w_rc, ?_⟩
  rw [hedge', hbuf]
  omega

/-- **Unified `ProcRowOk` assembler for open-data peer-`<FIN>` arrivals**:
discharges ALL 34 outer fields of `ProcRowOk` (including `gen_mono`, `cold_mask_sound`, all 28
non-`RowMatchesInc` `slot_wf` conjuncts, all 10 `NotBeforeInv` clauses, all 10 `DueInv` clauses
including `ack_deadline_armed` via `c'.ack_owed = true ∧ c'.owes = true`, `unacked_rto_armed`,
and `pending_report_pullable`, and `from_tw_clear`) given `RowMatchesInc` and the row/timer
readbacks already proved above. -/
theorem peerFin_procRowOk_of_match {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    {emitCwndRed : Bool} {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (_hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    -- Row / timer / recv / match facts already proved per slice:
    (hgen : c'.generation = c.generation)
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hack_owed' : c'.ack_owed = true) (howes' : c'.owes = true)
    (hcms' : ColdMaskSound c')
    (hclose : c'.reports.close = c.reports.close)
    (hring' : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)
    (hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length)
    (hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))))
    (hirs' : c'.recv.irs = c.recv.irs) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val) (hnext_le : c'.recv.next.val ≤ c.recv.edge.val)
    (had_eq : c'.ack_delay_ms = c2.ack_delay_ms) (hch_eq : c'.challenge = c2.challenge)
    (hsum_eq : c'.tx_base_sum = c2.tx_base_sum) (hlen_eq : c'.tx_max_len = c2.tx_max_len)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val)
    (hsyn_una : HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing))
    (hrto_fl : c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val)
    (hpers_fl : c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val)
    (hpers_w : PersistWake s'.clock c')
    (htw_ex : let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.incarnation.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val))
    (htw_only : c'.state ≠ .TimeWait → c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false)
    (hut_v : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val)))
    (hidle_pos : c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val)
    (hidle_ex : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c'))
    (hwake_eq : c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))))
    (hftw : c'.reopen.from_tw = false)
    (hkam_wf : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutm_wf : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR))
    (hrlo : 1000 ≤ c'.rtt.rto.val) (hrhi : c'.rtt.rto.val ≤ 60000)
    (hkaf : c'.keep_alive_from.val ≤ c'.now.val) (hus : c'.retrans.una_since.val ≤ c'.now.val)
    (hos : c'.outstanding_since.val ≤ c'.now.val) (hlh : c'.last_heard.val ≤ c'.now.val)
    (hps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val)
    (hmatch' : let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (hrtx : c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c')) :
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ProcRowOk mem laws config key s' l' at_ c' inc' := by
  intro es rest inc' l'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hft' : HasFourTuple c'.state := by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hncl' : c'.state ≠ .Closed := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnl' : c'.state ≠ .Listen := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hnss' : c'.state ≠ .SynSent := by rcases hst'3 with h0 | h0 | h0 <;> (rw [h0]; intro h; cases h)
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by unfold slotRecordId; rw [hgen]
  have hreadyR : RowReadyOrDeferred c' := Or.inl howes'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, _, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_gen⟩ := w_four hft
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_iss, g_max, g_uge, g_un, g_nm, g_win, g_mw, g_rv, g_rb,
      g_tx, g_cw, g_sb, g_agr, g_ends, -, -, -⟩ :=
    peerFin_slot_rows hRows hslot hst env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨-, f_smb, f_fp⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hst env hgo htk hfin_flight
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, hcfg2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hreset2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -,
    -, -⟩ := hin2 hrange
  have hrest_log : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    have hr := TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest (slotRecordId at_ c) x.t optRtt
      optUrg optCong emitCwndRed rs
    simpa [rest, es] using hr
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hst) (by rw [hcs_nm]; simp) hmatch0
  refine
    { gen_mono := gen_mono_proc (fun g hg => hRows.gen_mono at_ c g hslot hg) hgen hrest_log
      cold_mask_sound := hcms'
      live_no_reset := fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl
      live_no_close_report := fun _ => by rw [hclose]; exact hRows.live_no_close_report at_ c hslot hncl
      est_fin_none := fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      est_recv_fin := fun h => by rcases hst'3 with h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      rx_shift_eq := hring'.1
      retrans_limits_wf := by rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot
      syn_una_iss_sync := hsyn_una
      ts_offset_sync := fun _ => by
        have old := hRows.ts_offset_sync at_ c hslot hft
        have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by rw [htk.send_cold]; exact htso2
        simp only [ets, g_ends]; exact old
      receive_shift_sync := fun _ => by
        have old := hRows.receive_shift_sync at_ c hslot hft
        rw [g_agr]
        rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · rw [h0] at old; rcases hst'3 with h1 | h1 | h1 <;> rw [h1] <;>
            cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old)
        · simp [IsOpenDataState, h0] at hst
        · simp [IsOpenDataState, h0] at hst
      pre_sync_clean := ⟨fun h => absurd h hncl', fun h => absurd h hnl', fun h => absurd h hnss'⟩
      send_max_le_buf := fun _ => f_smb
      slot_wf := ⟨hring'.2.1, g_sr,
        hring'.2.2.1, g_sc, hearly_cap, g_kc, g_sb, hearly_runs,
        g_ad, g_ch, hkam_wf, hutm_wf, hidle_iff,
        fun h => absurd h hncl', fun h => absurd h hnl',
        fun _ => ⟨by rw [g_iss]; exact o_ci,
          by have := congrArg UScalar.val g_iss; omega,
          g_un, g_nm, by rw [g_max]; exact o_ml,
          by have := congrArg UScalar.val g_max; omega,
          g_win, g_mw, by rw [g_agr]; exact o_ss, by rw [g_agr]; exact o_rs,
          by rw [hirs']; exact o_cirs, by rw [hirs']; omega,
          by rw [hedge']; exact hnext_le, by rw [hedge']; omega,
          by rw [hedge', g_agr]; omega, by rw [hedge']; exact o_el,
          g_rv, g_rb, hrlo, hrhi, hkaf, hus, hos, hlh, g_tx, g_cw, f_fp,
          hring'.2.2.2, hps,
          by rw [hrid]; exact hmatch', by rw [hgen]; exact o_gen⟩⟩
      rto_floor := hrto_fl
      persist_floor := hpers_fl
      persist_at_una := hpers_w
      time_wait_exact := htw_ex
      time_wait_only := htw_only
      user_timeout_valid := hut_v
      idle_positive_and_eligible := hidle_pos
      idle_deadlines_exact := hidle_ex
      rtt_min_floor := by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot
      timers_wake_eq := hwake_eq
      owed_conn_replies := fun _ => hreadyR
      active_open_syn_due := fun h => absurd h hnss'
      ack_deadline_armed := fun _ _ _ _ _ => ⟨hncl', hnl', hnss', Or.inl ⟨hack_owed', howes'⟩⟩
      unacked_rto_armed := fun t0 ht0 =>
        ⟨una_lt_max_of_earliest (lwB := bufLaw laws) (lwE := runsLaw laws)
          (l := l') (nm := slotRecordId at_ c) hmatch'.snd_sync hft' (by rw [g_iss, g_max]; exact hiss_max)
          (le_trans g_un g_nm) ht0, Or.inl hreadyR⟩
      unacked_retransmit_armed := fun hlt => by
        by_cases htw : c'.state = .TimeWait
        · have e := congrArg UScalar.val (hmatch'.tw_una_max htw)
          omega
        · exact (hrtx htw hlt).imp_right (fun h => h.imp_right Or.inl)
      zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl hreadyR, fun _ => Or.inl hreadyR⟩
      fin_queued_progress := fun _ => Or.inl hreadyR
      fin_queued_ready := fun _ _ _ _ => hreadyR
      unsent_progress := fun _ _ _ _ => Or.inl hreadyR
      pending_reset_tracked := fun _ => howes'
      pending_report_pullable := fun h => absurd hmatch'.no_pending_obl h
      from_tw_clear := hftw
      ecn_hold_clock := hecn_hold_clock }

end Infrastructure

/-! ## Section 3: Per-slice discharges of `PeerFinOpenFields`, `AdvReactionOk`, & `ReactionStep` -/

section PerSlice

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### The ECN state on an accepted peer-`<FIN>` arrival (S3) -/

/-- The burst of an advancing ACK with a congestion record, as the RTT sample and urgent report
(`headEs`), the congestion record and the window-reduction record. -/
theorem burstEs_some_eq (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars) (b : Bool) :
    burstEs t optRtt optUrg (some cv) b ++ [] =
      TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd b t := by
  simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- The burst of an advancing ACK without a congestion record or window reduction of its own (the
SACK entry's reaction carries them), as its RTT sample and urgent report (`headEs`). -/
theorem burstEs_none_eq (t : Nat) (optRtt optUrg : Option Nat) (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg none false ++ rs = TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ rs := by
  simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- The burst of an advancing ACK that takes the SACK entry: its RTT sample and urgent report
(`headEs`), then the pre-entry congestion record `pre` (`exitCong`), no window reduction of its
own (the entry's reaction carries it). -/
theorem burstEs_exit_eq (t : Nat) (optRtt optUrg : Option Nat) (pre : Option CongestionVars)
    (rs : List (Entry Msg)) :
    burstEs t optRtt optUrg pre false ++ rs =
      (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++ rs := by
  cases pre <;> simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]

/-- **The ECN state an accepted open-data segment leaves past the ACK check**, for any receive
tail that answers `Reply.None` (text, URG and `<FIN>` steps keep the ECN state): the ACK-check
row's state with the `<CWR>` and CE steps on `ece_owed` (`tailEcnCe`, RFC 3168 section 6.1.3). -/
theorem peerFin_tail_ecn {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hnext2 : c2.recv.next.val < seq.LIMIT.val)
    (hfromtw2 : c2.reopen.from_tw = false) :
    c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce := by
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
      exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  -- `heard` and `note_timestamp` keep the agreement and the ECN state.
  let view := fun y : conn.Conn Bf Rn => (y.agreed, y.ecn)
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  have v4 : view c4 = view c3 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
        (by rw [hc3eq]; change c2.recv.next.val < _; exact hnext2)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  have v42 : view c4 = view c2 := v4.trans v3
  have h4agr : c4.agreed = c2.agreed := (Prod.mk.inj v42).1
  have h4ecn : c4.ecn = c2.ecn := (Prod.mk.inj v42).2
  have htail4 : TcpLayerTopDataGeneralGo.tailEcn c4 sg = TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
    unfold TcpLayerTopDataGeneralGo.tailEcn; rw [h4agr, h4ecn]
  -- The ECN steps.
  have v5 : c5.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      have hb : (ce && ecnOn c2) = true := by
        have h2 := hce.2
        rw [h4agr] at h2
        simp [ecnOn, hce.1, h2]
      unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
      simp only [hb, ↓reduceIte, htail4]
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      have hb : (ce && ecnOn c2) = false := by
        cases hc : ce
        · rfl
        · have := hoff hc
          rw [h4agr] at this
          simp [ecnOn, this]
      unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
      simp only [hb, Bool.false_eq_true, ↓reduceIte, htail4]
  -- The text, URG and `<FIN>` steps keep the ECN state.
  have h5re : c5.reopen = c2.reopen := by
    obtain ⟨hc5shape, -⟩ :=
      pre_text_shape_any hnext2 hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
    rw [hc5shape]
  have h6 : c6.ecn = c5.ecn :=
    TcpLayerSackEcn.arrive_text_ecn_eq _ _ _ _ c5 c6 sg bytes (by rw [h5re]; exact hfromtw2) hc6
  obtain ⟨-, hcl, hncl⟩ := htail hA
  have h6' : c'.ecn = c6.ecn := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨_, -, hc'⟩ := hncl h6c
      rw [hc']
  rw [h6', h6]
  exact v5

/-- **Our sent FIN lies below SND.MAX on an open-data row.** ESTABLISHED has none
(`RowsInv.est_fin_none`); CLOSE-WAIT has none, having taken the peer's FIN
(`RowReads.recv_fin_state`, `closeWait_fin_not_sent`); FIN-WAIT-2 has it acknowledged, below
SND.UNA = SND.MAX (`finWait2_una_eq_max`); FIN-WAIT-1, CLOSING and LAST-ACK have it
unacknowledged with SND.MAX = FIN + 1 (`fin_unacked_position`). -/
theorem open_fin_lt_max {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrfs : TcpLayerTopRowReads.RecvFinState c)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) :
    ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
  intro at' hsent
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hunacked : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .FinWait1 →
      at'.val < c.send.max.val := by
    intro hcl
    have hinc_mem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, -, -, het0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    obtain ⟨-, w_iss_una, w_una_next, w_next_max, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, hfin_wf, -, -, -⟩ :=
      (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hmax_buf := hRows.send_max_le_buf at_ c hslot hft
    have hpos := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position hmatch0 hcl at' hsent het0
      w_iss_una (by omega) hfin_wf hmax_buf
    omega
  rcases hst with h0 | h0 | h0 | h0 | h0 | h0
  · rw [hRows.est_fin_none at_ c hslot h0] at hsent; cases hsent
  · exact hunacked (Or.inr (Or.inr h0))
  · obtain ⟨hum, -, at2, hs2, hlt⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 h0
    rw [hsent] at hs2
    injection hs2 with he
    subst he
    have hv := congrArg UScalar.val hum
    omega
  · exact absurd hsent
      (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h0 (hrfs.1 h0) at')
  · exact hunacked (Or.inl h0)
  · exact hunacked (Or.inr (Or.inl h0))

/-- **The data end is past ISS on an open-data row** (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING, LAST-ACK; `TcpLayerTier1.eceDataEnd`). With our FIN sent at `at'` the data
end is SND.MAX - 1 ≥ `at'` (`hfinmax`, `open_fin_lt_max`) > ISS (`RowReads.fin_past_iss`).
With none sent, the log has no FIN of ours (`fin_sent_iff`), so the synchronized phase is
established: our SYN is acknowledged, and an unsent SYN (SND.MAX = ISS) would leave no SYN in
the log (`unsent_syn_no_syns`) and so none acknowledged. `handle_ece` (arrive.rs:1582) sets
`reduced_until` to the data end, so the marker then covers ISS + 1 (`MarkerCovers`). -/
theorem peerFin_iss_lt_dataEnd {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val) :
    c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  cases hf : c.send.fin with
  | Sent at' =>
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
    have h1 := hfiniss hft at' hf
    have h2 := hfinmax at' hf
    omega
  | None | Queued =>
    have hns : ∀ x, c.send.fin ≠ conn.Fin.Sent x := fun x hx => by rw [hf] at hx; cases hx
    rw [TcpLayerTier1.eceDataEnd_of_not_sent hns]
    have hof : ourFinSeq inc.proto = none :=
      (hm.fin_sent_iff hft).2 (by first | exact Or.inl hf | exact Or.inr hf)
    by_contra hlt
    have hmax : c.send.max.val = c.send.iss.val := by
      have := env.iss_le_una; have := env.una_le_max; omega
    have hinit := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto
      (hm.unsent_syn_no_syns hft hmax).1
    have hest : established inc.agreed inc.proto = false := by
      unfold established; rw [hinit]; simp [SndState.init]
    have hph := env.phase
    unfold phase at hph
    rw [hof, hest] at hph
    simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte] at hph
    split at hph
    · cases hph
    · split at hph <;> cases hph

/-- **The ECN row facts of an advancing ACK past `SND.UNA = ISS`, read from the run**, for any
open-data row whose receive tail keeps the ACK check's send state, agreement, RTT state and
retransmission timer and takes the `<CWR>` and CE steps on `ece_owed` (`tailEcnCe`): the facts
`adv_ecn_sync_row` and `adv_entry_ecn_sync_row` take, in or outside a SACK entry (the ACK check
is read with `accept_ack_ecn_walk`, which covers fast recovery and its entry). The ACK of our
`<FIN>` in CLOSING moves the ACK check's row to TIME-WAIT: `hc2tw` is read only under
`c'.state ≠ .TimeWait`. -/
theorem peerFin_adv_ecn_steps {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c'.state ≠ .TimeWait → c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ congestionNow (entries inc.log) = none)
    (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    (established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none) ∧
    c'.agreed = c.agreed ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val ∧
    c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val - c.send.una.val < 2147483648 ∧
    c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧
    c.send.iss.val < c.send.max.val ∧
    c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      (c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∨
        (TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack ∧
          c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      (c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        (TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack ∧
          c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.state ≠ .TimeWait → c.ecn.timer_hold = true →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat)) ∧
    c'.send.iss = c.send.iss ∧
    (x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have hestL : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none := by
    refine hbefore.imp (fun hiu => ?_) id
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce
  rw [← hecn'] at tc1 tc2 tc3 tc4
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -, -, -, -, -, agr2, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    a_fa⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- The ACK check keeps the FIN state (CLOSING to TIME-WAIT included; the ACK of our FIN in
  -- LAST-ACK is a `Drop`, not `Go`).
  have fin2 : c2.send.fin = c.send.fin := by
    obtain ⟨hF, hT⟩ := a_fa
    refine TcpLayerTopDataGeneralGoAdvCong.bool_cases' (fun h => (hF h).2.2.2.2.2.1) (fun h => ?_)
    have hT' := hT h
    by_cases h1 : c.state = .FinWait1
    · exact (hT'.1 h1).2.2.2.2.2.2.1
    · by_cases h2 : c.state = .Closing
      · exact (hT'.2.1 h2).2.2.2.2.2.2.1
      · by_cases h3 : c.state = .LastAck
        · exact absurd (hT'.2.2.1 h3).1 (by intro hh; cases hh)
        · exact (hT'.2.2.2 h1 h2 h3).2.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w7, w6, -⟩ :=
    TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws) (fun _ => env.cold)
      env.send_buf env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded
      env.flight_le env.next_lim env.send_shift hntw env.iss_le_una hgo hlift hadv range.2
  have hrto2 : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 c' := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [hrtt]
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
    rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
    simp [hece]
  refine ⟨hestL, by rw [hagr, agr2], by rw [hsend, una2']; exact huna',
    by rw [hsend, una2']; exact Nat.le_of_lt hadv,
    by rw [hsend, una2']; have := env.flight_le; omega, by rw [hsend, max2], by rw [hsend, fin2],
    (env.iss_le_una.trans_lt hadv).trans_le range.2, ?_,
    fun hc => (w3 hc).imp (fun k => ⟨by rw [tc1]; exact k.1, by rw [tc2]; exact k.2⟩)
      (fun hm => ⟨hm, by rw [tc1]; exact hm.2.2.2.1, by rw [tc2]; exact hm.2.2.2.2⟩),
    fun hc => (w2 hc).imp (fun k => ⟨by rw [tc1]; exact k.1, by rw [tc2]; exact k.2⟩)
      (fun hm => ⟨hm, by rw [tc1]; exact hm.2.2.2.1, by rw [tc2]; exact hm.2.2.2.2⟩),
    ?_, ?_, ?_, by rw [hsend, iss2], hcut_of⟩
  · -- ECN-Echo owed (RFC 3168 section 6.1.3)
    rw [tc4, hcex, hfl, w1]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [agr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hon, hb]
  · -- the hold kept
    intro h
    rw [tc3]; exact w4 h
  · -- the timer under the hold moved only later
    intro hntw' h
    rw [hrt' hntw']
    exact (w6 (hc2tw hntw') (w4 h)).1 (Or.inr h)
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro hntw' hece hon hng hcw
    have hh2 := w7 (hcut_of hece hon hng) hcw
    refine ⟨by rw [tc3]; exact hh2, ?_⟩
    have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val =
        min (c.now.val + c'.rtt.rto.val) seq.FAR.val := by
      rw [hrto2, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
        TcpLayerTopDataGeneralGo.connRtoU64_val_far]
      by_cases fits : c'.rtt.rto.val ≤ seq.FAR.val
      · rw [Nat.min_eq_left fits]
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
          Nat.min_eq_right (Nat.le_add_left _ _),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge fits))
            (Nat.le_add_left _ _))]
    have hr := (w6 (hc2tw hntw') hh2).2
    rw [hsat] at hr
    rw [hrt' hntw']
    exact_mod_cast hr


/-- **`RowMatchesInc.ecn_sync` of the processed row on an advancing ACK past `SND.UNA = ISS`**
outside a SACK entry, for any open-data row whose receive tail keeps the ACK check's send state,
agreement, RTT state and retransmission timer and takes the `<CWR>` and CE steps on `ece_owed`
(`tailEcnCe`): the peer `<FIN>` arrivals (`Established`, `FinWait1`, `CloseWait`) and the CLOSING
and LAST-ACK advancing ACK (CLOSING to TIME-WAIT included). The record's new
log is the receive, its RTT sample and urgent report, a congestion record and `cwndReduced`
exactly on a `handle_ece` cut (RFC 3168 section 6.1.2). Row facts from `peerFin_adv_ecn_steps`. -/
theorem peerFin_adv_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c'.state ≠ .TimeWait → c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ congestionNow (entries inc.log) = none)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsyn' : c'.state ≠ .SynSent)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val)
    (hcv : cv.cwnd = c2.congestion.cwnd.val) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) t))) := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  obtain ⟨hestL, hagr', huna'', huna, hspan, hmax, hfin, sent, hece, hnocut, hcut, hhold, hmono, hfloor,
      hiss', hcut_of⟩ :=
    peerFin_adv_ecn_steps env hm hst hseg hgo hc2tw hagr hsend hrtt hecn' hrt' hbefore hcex hlift hadv
      huna'
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsig : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := by
    intro hc
    exact TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hfl hact
      (TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv) hc (hmay hc)
  -- without a new reduction the receive's own entries keep the last reduction
  have hquiet : decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      TcpLayerTopDataGeneralGoSameAckFields.eceGuard c := fun hr hece hon => by
    by_contra hng
    exact absurd (hcut_of hece hon hng) (of_decide_eq_false hr)
  have hhi : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', -, hhi'⟩ :=
      TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift'
    rw [TcpLayerArrive.ok_inj hlift']
    exact hhi'
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hcw : decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On → c.congestion.recovery ≠ .Fast →
      c.congestion.cwnd.val ≤ cv.cwnd := by
    intro hr hece hon hnf
    have quiet : c2.congestion.recovery ≠ .Fast := fun h2 => hno_ent ⟨h2, fun h => hnf h.1⟩
    have h2 := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_guard_cwnd (runsLaw laws) env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong
      (by rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no)
      hntw env.next_lim env.send_shift hgo hlift hadv hhi hnf hon (by rw [← hfl]; exact hece)
      quiet (hquiet hr hece hon)
    have h3 : cv.cwnd = c.congestion.cwnd.val := by rw [hcv, h2]
    omega
  refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_ecn_sync_row hm hft hntw hestL hact hsyn
    env.snd_una huna'' hxt (TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv)
    hagr' huna hspan hmax hfin sent hece hoff ?_ hhold hmono hrto' hfloor hiss' hsyn'
    (fun _ => peerFin_iss_lt_dataEnd env hm hst hfiniss hfinmax)
    (TcpLayerTopDataGeneralGoAdvEcnRow.adv_noNew_of_row hm hft hestL hnew hquiet hcw)
  by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
  · obtain ⟨a1, a2⟩ := (hcut hc).resolve_right (fun hm => hno_ent hm.1.1)
    exact Or.inr ⟨decide_eq_true hc, a1, a2, hsig hc⟩
  · obtain ⟨a1, a2⟩ := (hnocut hc).resolve_right (fun hm => hno_ent hm.1.1)
    exact Or.inl ⟨decide_eq_false hc, a1, a2⟩

/-- Whether the SACK entry's loss reaction records the window reduction (`cwndReduced`, RFC 3168
section 6.1.2): on a `handle_ece` cut, or when the ACK check leaves the entry's marker with ECN on
(CWR owed, `reduced_until` at SND.MAX), as the native SACK entry does whenever ECN is on. -/
def pinEntryRed (c c2 : conn.Conn Bf Rn) (sg : arrive.Seg) : Bool :=
  decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) ||
    (ecnOn c && c2.ecn.cwr_owed && decide (c2.ecn.reduced_until = c.send.max))

/-- An advancing ACK that enters SACK loss recovery with ECN agreed leaves the ACK check's marker
at SND.MAX: `enter_sack_recovery` writes `reduced_until := SND.MAX` under ECN
(layers/tcp/src/arrive.rs ~866), after any `handle_ece` cut (`adv_ecn_walk`'s entry conjunct).
`hsaved`: the saved loss flight in fast recovery (`est_adv_saved_loss_flight`). -/
theorem peerFin_entry_marker_max
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hon : c.agreed.ecn = .On)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821) :
    c2.ecn.reduced_until = c.send.max := by
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  have hsum : c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := fun hF _ => by
    have := env.max_lim; have := range.2; have := hsaved hF
    have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨-, -, -, -, -, -, hmark⟩ :=
    TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws) (fun _ => env.cold)
      env.send_buf env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded
      env.flight_le env.next_lim env.send_shift hntw env.iss_le_una hgo hlift hadv range.2
  exact (hmark hent.1 hent.2 hon hsum).2.2.2.2

/-- **`RowMatchesInc.ecn_sync` of the processed row on an advancing ACK that enters SACK loss
recovery** (RFC 6675 section 5) past `SND.UNA = ISS`, generic over the open-data states as
`peerFin_adv_ecn_sync`: the record's new log is the receive, its RTT sample and urgent report, and
the entry's reaction, the loss detection, the congestion record and `cwndReduced` when the
window was reduced (`entryReaction` with `reduced := pinEntryRed c c2 sg`). `hrto'` is the
processed row's `rto_sync` on that log; the RTO at the receive's reaction is read from it with
`rto_append_quiet` (the loss detection, congestion record and `cwndReduced` keep the RTO). -/
theorem peerFin_entry_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {lost : UInt32}
    {cv : CongestionVars} {pre : Option CongestionVars}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ (congestionNow (entries inc.log) = none ∧
      established inc.agreed (inc.proto ++ [.received x]) = true))
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsyn' : c'.state ≠ .SynSent)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)))) := by
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  obtain ⟨hestL, hagr', -, -, -, hmax, -, sent, hece, hnocut, hcut, hhold, hmono, hfloor, hiss', -⟩ :=
    peerFin_adv_ecn_steps env hm (hst.imp_right (Or.imp_right (Or.imp_right Or.inl))) hseg hgo
      (fun _ => hc2tw) hagr hsend hrtt hecn' hrt' (hbefore.imp id And.left) hcex hlift hadv huna'
  have hes0 : ∀ e ∈ ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) : List (Entry Msg)),
      TcpLayerTopDataGeneralGoAdvEcnRow.AdvQuiet e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv e
        (List.mem_append_left _ he)
    · cases pre with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
      | some cv' =>
        exact TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv' e
          (List.mem_append_right _ he)
  have hestP : established inc.agreed (proj (entries inc.log ++ Entry.received x m ::
      (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)))) = true := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases hbefore with hiu | ⟨-, hestX⟩
    · have hestO : established inc.agreed inc.proto = true := by
        have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
        unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
      exact TcpLayerTopHandshakeTickTrace.established_mono _ _ _ hestO
    · have h1 := TcpLayerTopHandshakeTickTrace.established_mono inc.agreed (inc.proto ++ [.received x])
        (proj ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) : List (Entry Msg))) hestX
      rw [List.append_assoc, List.singleton_append] at h1
      exact h1
  have hquiet : ∀ e ∈ ((Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t) : List (Entry Msg)),
      TcpLayerTopDataGeneralGoSameAckReact.QuietReact e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inr ⟨t, lost, rfl⟩)
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨t, cv, rfl⟩
    unfold TcpLayerTopDataProcBurst.optCwnd at he
    split at he
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inl ⟨t, he⟩)
    · simp at he
  have hrto0 := (TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet tcpEndpointConfig.rto
    inc.agreed _ _ hestP (fun e he => Or.inl (hquiet e he))).1
  have hsplit : entries inc.log ++ Entry.received x m ::
      ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++ (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)) =
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t))) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t) := by
    simp
  rw [hsplit, hrto0] at hrto'
  refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_entry_ecn_sync_row hm hft hntw hestL hact
    hsyn hxt hes0 hagr' hmax sent hece hoff ?_ hhold hmono hrto' hfloor hiss' hsyn' ?_
  rotate_left
  · -- the marker covers the data end and ISS + 1: the entry's marker is SND.MAX
    intro hon
    have hru2 : c'.ecn.reduced_until = c2.ecn.reduced_until := by
      rw [hecn']; exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).2.1
    rw [hru2, peerFin_entry_marker_max env hst hgo hlift hadv hent hon hsaved]
    have hde := TcpLayerTier1.eceDataEnd_le_max c'.send
    have hmv : c'.send.max.val = c.send.max.val := by rw [hmax]
    have hi := peerFin_iss_lt_dataEnd env hm (hst.imp_right (Or.imp_right (Or.imp_right Or.inl)))
      hfiniss hfinmax
    have hdc := TcpLayerTier1.eceDataEnd_le_max c.send
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hcw' : c'.ecn.cwr_owed = c2.ecn.cwr_owed ∧ c'.ecn.reduced_until = c2.ecn.reduced_until := by
    rw [hecn']
    exact ⟨(TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).1,
      (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).2.1⟩
  cases hr : pinEntryRed c c2 sg
  · -- no reduction recorded: no cut and no entry marker, so the ECN state is kept
    have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
      intro hc
      unfold pinEntryRed at hr
      rw [decide_eq_true hc, Bool.true_or] at hr
      cases hr
    rcases hnocut hnc with ⟨a1, a2⟩ | ⟨hmk, -, -⟩
    · exact Or.inl ⟨rfl, a1, a2⟩
    · exfalso
      obtain ⟨-, -, hon, hcw2, hru2⟩ := hmk
      unfold pinEntryRed at hr
      have hon' : ecnOn c = true := by simp [ecnOn, hon]
      rw [decide_eq_false hnc, hon', hcw2, decide_eq_true hru2] at hr
      simp at hr
  · -- the reduction recorded: a `handle_ece` cut, or the entry's marker at SND.MAX
    refine Or.inr ⟨rfl, ?_⟩
    by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rcases hcut hc with ⟨a1, a2⟩ | ⟨-, b1, b2⟩
      · exact ⟨a1, Or.inl a2⟩
      · exact ⟨b1, Or.inr b2⟩
    · unfold pinEntryRed at hr
      rw [decide_eq_false hc, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hr
      obtain ⟨⟨-, hcw2⟩, hru2⟩ := hr
      exact ⟨hcw'.1.trans hcw2, Or.inr (hcw'.2.trans hru2)⟩

/-- **Unconditional `AdvReactionOk` on any non-advancing open-data peer-`<FIN>` arrival**
(`ack.val ≤ c.send.una.val`, with `optRtt = none`, `optUrg = none`, `optCong = none`,
`emitCwndRed = false`): because `acksNew = false`, no newly-acknowledged send exists and
`repairs = false`, discharging all 7 conjuncts of `AdvReactionOk` unconditionally. -/
theorem peerFin_nonAdv_advReactionOk {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64} {ceHon : Bool}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m none none none false := by
  intro x
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have huna_same : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hno_newly_acked : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [.received x])).una = true → False := by
    intro y hout hlt
    rw [huna_same] at hlt
    unfold outstanding at hout
    have h2 := (Bool.and_eq_true_iff.mp hout).2
    rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at h2
    rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at hlt
    have hsub := UInt32.toNat_sub y (sndState inc.agreed inc.proto).una
    have hy_lt := y.toNat_lt
    have hu_lt := (sndState inc.agreed inc.proto).una.toNat_lt
    have hfl : ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat < 2147483648 := by
      rw [hss0.2.1, hss0.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      have := env.una_le_max; have := env.flight_le
      omega
    omega
  refine ⟨?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), ?_, ?_⟩
  · intro _ _ _ _ _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y hout hlt)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y hout hlt)
  · intro hrep
    exfalso
    unfold repairs at hrep
    cases hle : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => simp [hle] at hrep
    | some e =>
      simp only [hle, show proj (entries inc.log) = inc.proto from rfl] at hrep
      have h2 := (Bool.and_eq_true_iff.mp hrep).2
      rw [hnew_f] at h2
      cases h2
  · intro _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y hout hlt)

/-- The ACK check on a non-advancing open-data arrival that carries a `<FIN>` or text (no
duplicate ACK) keeps the RTT state, the urgent pointer state and the Karn marker of the row
(`arrive_ack_with_sync_total_detail_spec`; on FIN-WAIT-1 the stage detail, our FIN not acknowledged
by an ACK of nothing new). -/
theorem peerFin_nonAdv_c2_kept {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64}
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    c2.rtt = c.rtt ∧ c2.send_cold.urgent = c.send_cold.urgent ∧
      c2.send_cold.urgent_active = c.send_cold.urgent_active ∧ c2.karn = c.karn := by
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, -, -, hsame_tot, hdup_tot, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have hskip : ((sg.flags &&& arrive.FIN) != 0#u8) = true ∨ sg.text ≠ 0#usize := by
    rcases hfin with hfin | htext
    · have h1 := TcpLayerArrive.has_fin sg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
      exact Or.inl ((TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin))
    · exact Or.inr htext
  by_cases hfw1 : c.state = .FinWait1
  · obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, r_dup, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
        env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hcr : c2.rtt = r.rtt ∧ c2.send_cold.urgent = r.send_cold.urgent ∧
        c2.send_cold.urgent_active = r.send_cold.urgent_active ∧ c2.karn = r.karn := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => by rw [(r_after.1 h).2]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun h => ?_)
      obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h hfw1
      cases hid : r.idle with
      | Off => rw [hfw_off hid]; exact ⟨rfl, rfl, rfl, rfl⟩
      | On => obtain ⟨_, _, e, _, _⟩ := hfw_on hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, before, -, -, -, -, -, hbkarn, -, -, -, hdup⟩ := r_dup hnadv
    obtain ⟨hkseq, hksent, hkact, -⟩ := hdup
    have hnodup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) ≠ true := by
      rcases hskip with hskip | hskip <;> simp [hskip]
    have hka : r.karn.active = before.karn.active := hkact (Or.inl hnodup)
    have hrk : r.karn = before.karn := by
      cases hrk0 : r.karn; cases hbk0 : before.karn
      rw [hrk0, hbk0] at hkseq hksent hka; simp only at hkseq hksent hka; congr
    exact ⟨hcr.1.trans (r_same hnadv).1, hcr.2.1.trans (r_same hnadv).2.2.1.1,
      hcr.2.2.1.trans (r_same hnadv).2.2.1.2, hcr.2.2.2.trans (hrk.trans hbkarn)⟩
  · have hns2 : c.state ≠ .Closing := by
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        try (rw [h0]; intro e; cases e)
      all_goals simp [IsOpenDataState, h0] at hst
    have hns3 : c.state ≠ .LastAck := by
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        try (rw [h0]; intro e; cases e)
      all_goals simp [IsOpenDataState, h0] at hst
    obtain ⟨hrtt2, -, hurgs2, -⟩ := hsame_tot hfw1 hns2 hns3 hrange hnadv
    obtain ⟨_, before, -, -, -, -, -, hbkarn, -, -, -, hdup⟩ := hdup_tot hfw1 hns2 hns3 hrange hnadv
    obtain ⟨hkseq, hksent, hkact, -⟩ := hdup
    have hnodup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) ≠ true := by
      rcases hskip with hskip | hskip <;> simp [hskip]
    have hka : c2.karn.active = before.karn.active := hkact (Or.inl hnodup)
    have hrk : c2.karn = before.karn := by
      cases hrk0 : c2.karn; cases hbk0 : before.karn
      rw [hrk0, hbk0] at hkseq hksent hka; simp only at hkseq hksent hka; congr
    exact ⟨hrtt2, hurgs2.1, hurgs2.2, hrk.trans hbkarn⟩

#print axioms peerFin_nonAdv_c2_kept

/-- **Unconditional `rto_sync`, `last_send_rto`, `karn_sync`, and `urgent_sync`** on any
non-advancing open-data peer-`<FIN>` arrival (`ack.val ≤ c.send.una.val`, `c'.rtt = c.rtt`,
`c'.karn = c.karn`, `c'.send_cold.urgent/urgent_active` kept, `optRtt = none`, and `es`
contains no `.rtt`/`.rttCleared`/`.timerExpired` entries). -/
theorem peerFin_nonAdv_rto_last_karn_urgent {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {es : List (Entry Msg)} {ceHon : Bool}
    (_hRows : RowsInv mem laws config key s cs l) (_hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hestL : established inc.agreed inc.proto = true)
    (hestAfter : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] none)]) = true)
    (hes : ∀ e ∈ es, ReactEntry e) (hnortt : ∀ e ∈ es, e.isRtt = false)
    (old : TcpLayerTopRowRecovery.RtoEst c inc) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    TcpLayerTopRowRecovery.RtoEst c' inc' := by
  intro x inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, -, -, -, -, hagr2, -, -, -, hidle2, -⟩ := hin2 hrange
  have hnonadv_c2 := peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hst env hseg hfin hgo hlift hnadv
  have hrtt' : c'.rtt = c.rtt := by rw [htk.rtt]; exact hnonadv_c2.1
  have hurgs' : c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active := by
    rw [htk.send_cold]; exact ⟨hnonadv_c2.2.1, hnonadv_c2.2.2.1⟩
  have hiss' : c'.send.iss = c.send.iss := by rw [htk.send, hiss2]
  have huna' : c'.send.una = c.send.una := by rw [htk.send, huna2]; simp [hnadv]
  have hmax' : c'.send.max = c.send.max := by rw [htk.send, hmax2]
  have hagr' : c'.agreed = c.agreed := htk.agreed.trans hagr2
  have hkarn' : c'.karn = c.karn := by rw [htk.karn]; exact hnonadv_c2.2.2.2
  have hlog : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [procInc_entries]; simp
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hws := cwndOnly_proj hes
  have hrto_eq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    change rtoAfter tcpEndpointConfig.rto inc.agreed _ = _
    rw [hlog]
    have hrec_rto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.received x m]) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (.received x m) hestL trivial
    have hest_rec : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact hestAfter
    rw [TcpLayerTopDataGeneralGoAdvRtt.rtoAfter_append_react tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ [Entry.received x m]) es hest_rec hes hnortt, hrec_rto]
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have huna_same : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hnxt_same : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      (sndState inc.agreed inc.proto).nxt :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.2
  have hiss_same : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
      (sndState inc.agreed inc.proto).iss :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.1
  have hout_eq : ∀ y, outstanding (sndState inc.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y := by
    intro y
    rw [hproto, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    unfold outstanding; rw [hiss_same, huna_same, hnxt_same]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `rto_sync`
    intro _; rw [hrto_eq, hrtt']; exact hmatch0.rto_sync hft
  · -- `last_send_rto`
    have h0 := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto
      (lwB := bufLaw laws) (lwE := runsLaw laws) (l' := l') (nm' := nm')
      (optRtt := none) (es2 := es) (x := x) (m := m) (t := x.t) (row := c') hestL hestAfter hes
      hnortt (hmatch0.last_send_rto hft hestL)
      (fun z hz => by
        have : outstanding (sndState inc.agreed inc'.proto) z = true := by
          simpa [inc', TcpLayerTopDataProcBurst.optEntry] using hz
        rw [hout_eq] at this; exact this)
    simpa [inc', TcpLayerTopDataProcBurst.optEntry] using h0
  · -- `karn_sync`
    intro _
    obtain ⟨hk1, hk2⟩ := hmatch0.karn_sync hft
    rw [hkarn', huna', hmax', hagr']
    have hlen_old : (entries inc.log).length ≤ (entries inc'.log).length := by rw [hlog]; simp
    have hget_old : ∀ i, i < (entries inc.log).length →
        (entries inc'.log)[i]? = (entries inc.log)[i]? := by
      intro i hi; rw [hlog, List.append_assoc, List.getElem?_append_left hi]
    have htake_old : ∀ i, i ≤ (entries inc.log).length →
        (entries inc'.log).take i = (entries inc.log).take i := by
      intro i hi; rw [hlog, List.append_assoc, List.take_append_of_le_length hi]
    have hno_sent : ∀ i, (entries inc.log).length ≤ i → i < (entries inc'.log).length →
        ∀ s0 n0, (entries inc'.log)[i]? ≠ some (.sent s0 n0) := by
      intro i hge hlt s0 n0 heq
      rw [hlog, List.append_assoc, List.getElem?_append_right hge] at heq
      cases hi0 : i - (entries inc.log).length with
      | zero => rw [hi0] at heq; simp at heq
      | succ j =>
        rw [hi0] at heq
        change es[j]? = some (.sent s0 n0) at heq
        have hmem := List.mem_of_getElem? heq
        rcases hes _ hmem with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> cases h0
    refine ⟨fun hact => ?_, fun hoff hinact i s0 n0 hilt hget hss hso y hlo hhi hocc => ?_⟩
    · obtain ⟨h1, h2, i, s0, n0, hi, hget, ht, hss, hso, hocc⟩ := hk1 hact
      refine ⟨h1, h2, i, s0, n0, Nat.lt_of_lt_of_le hi hlen_old, by rw [hget_old i hi]; exact hget,
        ht, by rw [htake_old i (Nat.le_of_lt hi)]; exact hss, ?_, hocc⟩
      intro j hj hne z m0 hgetj
      by_cases hlt0 : j < (entries inc.log).length
      · rw [hget_old j hlt0] at hgetj
        intro hssj y hy houts
        exact hso j hlt0 hne z m0 hgetj
          (by rw [← htake_old j (Nat.le_of_lt hlt0)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [← htake_old l hl_le]; exact houts l hl1 hl2)
      · exact False.elim (hno_sent j (by omega) hj z m0 hgetj)
    · have hi : i < (entries inc.log).length := by
        by_contra hge; exact hno_sent i (by omega) hilt s0 n0 hget
      rw [hget_old i hi] at hget
      rw [htake_old i (Nat.le_of_lt hi)] at hss
      have hso0 : sentOnce inc.agreed (entries inc.log) i s0 := by
        intro j hj hne z m0 hgetj hssj y hy houts
        exact hso j (Nat.lt_of_lt_of_le hj hlen_old) hne z m0
          (by rw [hget_old j hj]; exact hgetj)
          (by rw [htake_old j (Nat.le_of_lt hj)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [htake_old l hl_le]; exact houts l hl1 hl2)
      rcases hk2 hoff hinact i s0 n0 hi hget hss hso0 y hlo hhi hocc with
        ⟨k, tk, rk, hik, hklt, hkget⟩ | ⟨k, ek, hik, hklt, hkget, hkind⟩
      · exact Or.inl ⟨k, tk, rk, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget⟩
      · refine Or.inr ⟨k, ek, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget, ?_⟩
        cases ek with
        | lossDetected _ _ | timerExpired _ => exact hkind
        | sent z _ =>
          rw [htake_old k (Nat.le_of_lt hklt)]; exact hkind
        | _ => exact hkind
  · -- `urgent_sync`
    intro _
    have hurgE : urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log) := by
      rw [hlog, TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
        TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
    have hcw_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
        (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced inc.agreed p t)
        _ _ hws
    have hrx_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
        ackedStreamOffset inc.agreed inc.proto := by
      have h := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed inc.proto x
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
      simp only [hlt_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hold := hmatch0.urgent_sync hft
    change match urgentEndOffset (entries inc'.log) with | none => _ | some _ => _
    cases hurg0 : urgentEndOffset (entries inc.log) with
    | none => simpa [hurgE, hurg0, hurgs'.2] using hold
    | some u =>
      simp only [hurg0] at hold
      have hagr_inc' : inc'.agreed = inc.agreed := rfl
      simp only [hurgE, hurg0, hurgs'.1, hurgs'.2, hiss', hagr_inc', hproto, hcw_off, hrx_off]
      exact hold
  · -- the RTO estimate: no sample, the old row's estimate (`RowRecovery.rto_est_sync`)
    intro _; rw [hrto_eq, hrtt']; exact old hft

/-- **Unconditional `owed_sync`** on any `CloseWait` duplicate `<FIN>`, accepted or let through by
the zero-window allowance (which owes one more reply, the ACK of RCV.NXT, RFC 9293 section 3.8.6.1):
`c'.ack_owed = true`, `c'.recv.next = c.recv.next`, and `c.send.iss < c.send.una ≤ c.send.next`
rules out `.synAck`. -/
theorem peerFin_closeWait_dup_owed_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hun : c.send.una.val ≤ c.send.next.val)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hrn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwin : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hack_owed' : c'.ack_owed = true) (hnext' : c'.recv.next = c.recv.next)
    (hedge' : c'.recv.edge = c.recv.edge) :
    Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro _ r hr
  have hws := cwndOnly_proj hes
  change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
  rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  -- An owed reply of the old log, or (zero-window allowance) the ACK of RCV.NXT it adds.
  have hr0 : r ∈ owedReplies inc.agreed inc.proto ∨ r = .ack (UInt32.ofNat c.recv.next.val) := by
    rcases hverd with hv | hv
    · obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x hact hv env.phase hmatch0.not_ended
      rw [howed] at hr
      exact Or.inl hr
    · obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact hv env.phase hmatch0.not_ended
      rw [howed, List.mem_append, List.mem_singleton, hrn] at hr
      exact hr
  rcases hr0 with hr | rfl
  · rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, hle, hle2⟩ | ⟨rfl, _⟩ | ⟨rfl, hsyn⟩
    · exact Or.inl ⟨n, rfl, hack_owed', by rw [hnext']; exact hle, by rw [hnext', hedge']; exact hle2⟩
    · exact Or.inr (Or.inl ⟨rfl, hack_owed'⟩)
    · exfalso; have := congrArg UScalar.val hsyn; omega
  · exact Or.inl ⟨_, rfl, hack_owed', by rw [hnext']; simp [le32],
      by rw [hnext', hedge']; exact TcpLayerTopInv.owedWindow_self _ _ hrwin⟩

/-- **`owed_sync` on any bare in-order `<FIN>`** (`c'.ack_owed = true`, `c'.recv.next.val = c.recv.next.val + 1`,
and `c.send.iss < c.send.una` or `c'.send.next = c.send.next`): an owed ACK stays at or below the
new RCV.NXT and keeps its serial window, since RCV.NXT moves up to at most the kept offered edge
(`owedWindow_after_receive`). -/
theorem peerFin_bare_owed_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hnext_ok : c.send.next = c.send.iss → c'.send.next = c'.send.iss)
    (hact : x.d.action = .process) (hverd : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hack_owed' : c'.ack_owed = true)
    (hmono : c.recv.next.val ≤ c'.recv.next.val) (hcap : c'.recv.next.val ≤ c.recv.edge.val)
    (hedge' : c'.recv.edge = c.recv.edge) :
    Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro _ r hr
  have hws := cwndOnly_proj hes
  obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
    inc.proto x hact hverd env.phase hmatch0.not_ended
  change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
  rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hr
  rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _⟩ | ⟨rfl, hsyn⟩
  · refine Or.inl ⟨n, rfl, hack_owed', (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).1, ?_⟩
    rw [hedge']
    exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).2
  · exact Or.inr (Or.inl ⟨rfl, hack_owed'⟩)
  · exact Or.inr (Or.inr ⟨rfl, hnext_ok hsyn⟩)

/-- Helper: on any bare in-order `<FIN>` (`Established`, `FinWait1`, or `FinWait2`), discharges
BOTH `Fld.ts_sync` AND `c.idle = .Off → c'.probes_unanswered = c.probes_unanswered` directly from
`aogw_go_tail` + `arrive_text_bare_fin` + `finTail_fin` + `arrive_fin_spec`. -/
private theorem peerFin_bare_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (hnss' : c'.state ≠ .SynSent)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · rw [h0] at hst2; exact Or.inl hst2
    · cases hsf : c.send.fin with
      | Sent at' =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · rw [h0] at hst2; exact Or.inr (Or.inr hst2)
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', st', c2', hst', -, hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
  have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
    by_contra hn; cases (hout' (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hidle2, -, -, -, -, -, -,
    hpr2, -⟩ := hin2' hr
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hkeep_text : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.probes_unanswered = c5.probes_unanswered ∧ c6.state ≠ .Closed := by
    intro c5 c6 hs5 hr5 htxt
    have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
      rw [hs5]; exact hst2_open
    have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 c5 sg bytes hst5_open hfin' hsyn'
      (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
      (by rw [hr5]; exact hpos)
    obtain ⟨c6b, hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 (by rw [hr5]; exact hroom) (by rw [hr5]; exact hfresh)
      (by rw [hr5]; have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    rw [hbare, htailFin] at htxt; obtain rfl := TcpLayerArrive.ok_inj htxt.symm
    obtain ⟨c6c, hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 (by change c5.recv.next.val < _; rw [hr5]; exact env.next_lim)
    rw [hfinRun] at hrun''; obtain rfl := TcpLayerArrive.ok_inj hrun''
    obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ :=
      hfreshSpec (by change c5.recv.fin = false; rw [hr5]; exact hfresh)
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : c5.idle with
      | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hsf
        by_cases hgt : c5.send.una.val > at0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : c5.idle with
          | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
  obtain ⟨L, W, isAcc, c3a, c4a, c5a, c6a, hL, hW, hacc, hc3a, hc4aa, hc4ba, hc5aa, hc5ba, hc6a, htaila⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
    hc3a hc4aa hc4ba hc5aa (fun h => hc5ba (fun hc => h hA hc))
  have hk6 := hkeep_text c5a c6a (by rw [hc5shape]) (by rw [hc5shape]; exact hrecv2) hc6a
  obtain ⟨_, _, hncl_t⟩ := htaila hA
  obtain ⟨_, _, hc'eq⟩ := hncl_t hk6.2.2.2.2
  constructor
  · refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
      hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
    intro _ c4b c5b c6b hs5 hr5 hc6b h54a h54b h54c hc'eqb
    have hk := hkeep_text c5b c6b hs5 hr5 hc6b
    rw [hc'eqb]
    exact ⟨hk.1.trans h54a, hk.2.1.trans h54b, hk.2.2.1.trans h54c⟩
  · intro hoff0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3a] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4a.probes_unanswered = c3a.probes_unanswered := by
      cases hs : c3a.agreed.stamps with
      | Off => rw [hc4ba (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3a sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4aa hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5a.probes_unanswered = c4a.probes_unanswered := by
      by_cases hce : ce = true ∧ c4a.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4a with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4a sg with ece_owed := true } }
        rw [hc5aa hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4a.agreed.ecn = .Off := fun hc => by
          cases he : c4a.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5ba hoff]
    have hc'pr : c'.probes_unanswered = c6a.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, hk6.2.2.2.1, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3a).2 (hidle2.trans hoff0), hpr2]

/-- Helper: on any `CloseWait` duplicate `<FIN>` (`c.recv.fin = true`, accepted or let through by
the zero-window allowance),
discharges BOTH `Fld.ts_sync` AND `c.idle = .Off → c'.probes_unanswered = c.probes_unanswered`. -/
private theorem peerFin_closeWait_dup_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (hnss' : c'.state ≠ .SynSent)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfin)
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', st', c2', hst', -, hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
  have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
    by_contra hn; cases (hout' (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hidle2, -, -, -, -, -, -,
    hpr2, -⟩ := hin2' hr
  have hkeep_text : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.probes_unanswered = c5.probes_unanswered ∧ c6.state = c5.state := by
    intro c5 c6 hs5 hr5 htxt
    have h1 := arrive_text_closeWait_fin
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      c5 sg bytes (hs5.trans hcw2) (by rw [hr5]; exact hrfin) hfin_u8 (by rw [hr5]; exact env.next_lim)
    rw [h1] at htxt
    have hc6eq := (TcpLayerArrive.ok_inj htxt).symm
    rw [hc6eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  constructor
  · rcases hverd with hverd | hverd
    · refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
        hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
      intro _ c4b c5b c6b hs5 hr5 hc6b h54a h54b h54c hc'eqb
      have hk := hkeep_text c5b c6b hs5 hr5 hc6b
      rw [hc'eqb]
      exact ⟨hk.1.trans h54a, hk.2.1.trans h54b, hk.2.2.1.trans h54c⟩
    · -- The zero-window allowance: processed, not taken (RFC 7323 section 4.3 records nothing).
      refine peerFin_ts_sync_outside hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
        hrun htk hnow' hedge' hnext_ge ?_ ceHon q samp hes
      intro c5b c6b hs5 hr5 hc6b
      have hk := hkeep_text c5b c6b hs5 hr5 hc6b
      exact ⟨hk.1, hk.2.1, hk.2.2.1, by rw [hk.2.2.2.2, hs5, hcw2]; intro h; cases h⟩
  · intro hoff0
    obtain ⟨_, _, isAcc, c3a, c4a, c5a, c6a, -, -, -, hc3a, hc4aa, hc4ba, hc5aa, hc5ba, hc6a, htaila⟩ :=
      aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
    obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
      hc3a hc4aa hc4ba hc5aa hc5ba
    have hk6 := hkeep_text c5a c6a (by rw [hc5shape]) (by rw [hc5shape]; exact hrecv2) hc6a
    obtain ⟨_, hc'eq, -⟩ := htaila (by rw [hk6.2.2.2.2, hc5shape, hcw2]; intro h; cases h)
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3a] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4a.probes_unanswered = c3a.probes_unanswered := by
      by_cases hAS : isAcc = true ∧ c3a.agreed.stamps = .On
      · obtain ⟨hA, hs⟩ := hAS
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3a sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4aa hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
      · rw [hc4ba (fun hA => by cases hs : c3a.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
    have h5pr : c5a.probes_unanswered = c4a.probes_unanswered := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4a.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4a with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4a sg with ece_owed := true } }
        rw [hc5aa hce.1 hce.2.1 hce.2.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : isAcc = true → ce = true → c4a.agreed.ecn = .Off := fun hA hc => by
          cases he : c4a.agreed.ecn; rfl; exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5ba hoff]
    have hc'pr : c'.probes_unanswered = c6a.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, hk6.2.2.2.1, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3a).2 (hidle2.trans hoff0), hpr2]

/-- **`Fld.cong_sync` on the bare in-order `<FIN>` in `FinWait2` at an ACK that does not advance**
(`FinWait2 → TimeWait`, `SEG.ACK ≤ SND.UNA`: the same ACK or an old one), for the record's new log with `quietReaction` after the receive. With
SND.UNA = SND.MAX (`TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`) the SACK check cannot enter fast recovery, so the
ACK check keeps the recovery state (`same_ack_congestion`), and a `<FIN>` is no duplicate ACK, so
no congestion record answers a fast retransmit. With no outstanding octets, any round whose
count is reset by SACK ingest has no send left to count. -/
theorem peerFin_finWait2_same_ack_cong_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw2 : c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    {a : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true)
    (reduced : Bool) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' x.t reduced)) := by
  intro x
  obtain ⟨hum, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery := by
    have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hnodup_cond)).1
    exact e.trans hframe.2.2.1
  have hkept : c2.congestion.recovery = c.congestion.recovery := by
    rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
    · rw [same]; exact hc3
    · exfalso
      have hlt := entered.2.2.1
      rw [pre.1, pre.2.1, hum] at hlt
      exact Nat.lt_irrefl _ hlt
  obtain ⟨_c5, _c6, -, -, -, -, -, -, -, -, htk, -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun none hready
  exact peerFin_est_bare_same_ack_cong_sync hmatch0 env
    (peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hfw2])
      (by rw [hfw2]; intro h; cases h))
    hseg hack hfin hgo htk hlift hle hkept reduced

/-- Helper: on any bare in-order `<FIN>` (`Established`, `FinWait1`, `FinWait2`), `c'.early.rows = c.early.rows`
and `c'.outstanding_since = c2.outstanding_since`. -/
private theorem peerFin_bare_early_and_outstanding {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c')) :
    c'.early.rows = c.early.rows ∧ c'.outstanding_since = c2.outstanding_since := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, -⟩ := open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · left; rw [h0] at hst2; exact hst2
    · cases hsf : c.send.fin with
      | Sent at0 =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at0.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · right; right; rw [h0] at hst2; exact hst2
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
    hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hc5shape]; exact hst2_open
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (open_data_has_four_tuple hopen) |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 c5 sg bytes hst5_open hfin' hsyn'
    (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
    (by rw [hrecv5]; exact hpos)
  obtain ⟨c6b, hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by rw [hrecv5]; exact hroom) (by rw [hrecv5]; exact hfresh)
    (by rw [hrecv5]; have : c.recv.next.val < c.recv.edge.val := hroom; omega)
  rw [hbare, htailFin] at hc6; obtain rfl := TcpLayerArrive.ok_inj hc6.symm
  obtain ⟨c6', hr', -, hfr⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < _; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hr'; obtain rfl := TcpLayerArrive.ok_inj hr'
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ :=
    hfr (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  have h6keep : c6.early.rows = c5.early.rows ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.state ≠ .Closed := by
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : c5.idle with
      | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : c5.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : c5.idle with
          | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
  obtain ⟨_, _, hncl_t⟩ := htail hA
  obtain ⟨_, _, hc'eq⟩ := hncl_t h6keep.2.2
  refine ⟨?_, ?_⟩
  · have h1 : c'.early.rows = c6.early.rows := by rw [hc'eq]
    have h2 : c5.early.rows = c2.early.rows := by rw [hc5shape]
    rw [h1, h6keep.1, h2, hstorage.2]
  · have h1 : c'.outstanding_since = c6.outstanding_since := by rw [hc'eq]
    have h2 : c5.outstanding_since = c2.outstanding_since := by rw [hc5shape]
    rw [h1, h6keep.2.1, h2]

/-- The reduction marker's facts (clause 11, `hcov` and `hin` of `same_ack_ecn_sync_open`) on the
same-ACK quiet reaction `quietReaction c c' t (decide (eceCut c sg))`: a `cwndReduced` last is a
`handle_ece` cut, whose marker is the data end (`hru`), past ISS (`hde`); a reaction that records
no window reduction leaves `handle_ece`'s guard in force under ECN-Echo with ECN on. -/
theorem quiet_marker_facts {c c' : conn.Conn Bf Rn} {sg : arrive.Seg} {t : Nat}
    {f : TcpProtoSpec.Flags} (hfl : f = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hde : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val)
    (hru : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) :
    (∀ (rs0 : List (Entry Msg)) t', TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) =
        rs0 ++ [.wire (.cwndReduced t')] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val) ∧
    (proj ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) : List (Entry Msg))) = [] →
      f.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
  refine ⟨fun rs0 t' h => ⟨hde, ?_⟩, fun hp hece hon => ?_⟩
  · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rw [hru hc]
    · exfalso
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at h
      rw [decide_eq_false hc] at h
      split at h
      · have h0 := congrArg List.length h
        simp at h0
      · have h0 := congrArg List.getLast? h
        simp at h0
  · by_contra hng
    have hb : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece]
    have hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := ⟨hb, hng⟩
    have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) := by
      rintro ⟨-, -, h0⟩
      apply hng
      right
      rw [← h0, hru hc]
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at hp
    simp only [hne, ↓reduceIte, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd] at hp
    simp [proj, Entry.event?] at hp

#print axioms quiet_marker_facts

/-- **Discharged `FinWait2 → TimeWait` bare in-order `<FIN>` `ProcRowOk` + `AdvReactionOk` +
`ReactionStep`**: proves `c.send.una = c.send.max`, discharges `AdvReactionOk` (when
`optCong = none`), ALL 34 outer `ProcRowOk` fields, and **57/59 `RowMatchesInc` fields**
(including `alive_sync` from `hpr_off` — zero residual under `RowRecords` — `owed_sync` from
the owed ACK's serial window, `retrans_sync` and `retrans_timer_ge_lastSend` vacuously via `una = max`,
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync`, `time_wait_exact`, `tw_una_max`,
`tw_probe_clear`, `tw_retransmit_clear`), leaving only `cong_sync`, `ecn_sync`,
`hpr_off`, and `ReactionStep`. -/
theorem peerFin_finWait2_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw2 : c.state = .FinWait2) (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hack_le : ack.val ≤ c.send.max.val)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs : List (Entry Msg) :=
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨hum, _, at0, hfin0, hat0_lt⟩ :=
    TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
  have hsamp_none : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hrtt_none : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  rw [hsamp_none, hrtt_none]
  rw [hsamp_none] at hready
  have hstep := hleaf
  -- the witnesses: no congestion record in the burst, the same-ACK quiet reaction after it
  -- (SND.UNA = SND.MAX, so the SACK check enters no recovery and a `<FIN>` is no duplicate ACK)
  let rs : List (Entry Msg) := TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
    (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he =>
    ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he),
      TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time _ _ _ _ e he⟩
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he => by
    rcases TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he with
      ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)
      m none none none false :=
    peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
  refine ⟨none, false, rs, hreact_full, hrs, hstep, ?_⟩
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
  let es := burstEs x.t none none none false ++ rs
  let rest := advRest (slotRecordId at_ c) x.t none none none false rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', hrfin',
      hearly0, hrep', hgen, hends', _, _, hnow', _, _, hrq, _, _, _, _, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready
  obtain ⟨htw_st, _, _, _, htw_ent, hst_sync, _, _, htw_ex0⟩ :=
    peerFin_finWait2_bare_state_sync hR hRows hslot hcs_nm hmatch0 env hfw2 hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack', htw_kao', hon_pr, hpa_eq⟩ :=
    peerFin_bare_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inr hfw2)) hfresh
      hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
      none hready (fun _ => hum) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs hle => by
    rw [hfin0] at hs; cases hs; omega
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hfw2]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hum' : c'.send.una = c'.send.max := by
    apply UScalar.eq_of_val_eq
    have h1 := le_trans g_un g_nm
    have h2 := congrArg UScalar.val g_max
    have h3 := congrArg UScalar.val hum
    omega
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inr (Or.inr hfw2)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := bts) hRows hslot hopen hmatch0
    env hseg hack (Or.inl hfin) hgo htk hlift hnadv hiss_max hestL hready hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_bare_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hroom hseg hrst hsyn
    hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun htk hnow' hedge' (by omega)
    (by rw [htw_st]; intro h; cases h) (arv.ce && ecnOn c) [] none hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun hntw => absurd htw_st hntw)
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft
      (fun h => by
        obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; omega) (by have : c.recv.next.val < c.recv.edge.val := hroom; rw [hnext']; omega)
      hedge'
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) :=
    fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := peerFin_bare_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hroom hseg
    hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready hirs' hedge' hes
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrid : slotRecordId at_ c' = slotRecordId at_ c := by unfold slotRecordId; rw [hgen]
    have h := peerFin_finWait2_same_ack_cong_sync (l' := l ++ r_evs) (m := m) hR hRows hslot hcs_nm
      hmatch0 env hfw2 hfresh hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd
      hchecks.1 hchecks.2 hgo hrun hlift (by rw [hum]; exact hack_le) hready
      (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
    rw [hrid] at h
    exact h
  -- `ecn_sync`: SND.UNA = SND.MAX, so the ACK check takes no SACK entry and the bare `<FIN>` starts
  -- no duplicate ACK; the ECN state is the `handle_ece` step's (`same_ack_ecn_walk`,
  -- `same_ack_handle_ece`) with the tail's CE and `<CWR>` steps (`peerFin_tail_ecn`); the row enters
  -- TIME-WAIT, whose retransmission timer is off (`seq.FAR`).
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    have hle : ack.val ≤ c.send.una.val := by rw [hum]; exact hack_le
    obtain ⟨ack0, hlift0, hlo0, -⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hlo1 : c.send.una.val - c.send.max_window.val ≤ ack.val := by
      rw [TcpLayerArrive.ok_inj hlift0]; exact hlo0
    obtain ⟨_, _, hrecv2, _, _, _, _, _, _⟩ :=
      open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hack_le⟩ hgo
    have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
    have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
      (by rw [hrecv2]; exact env.next_lim) hfromtw2
    obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg
      (if sackUsed c decoded sg arv.ce then arv.ce else false)
    rw [← htail] at tc1 tc2 tc3 tc4
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hcex : x.d.ceHonored =
        ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
      (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
        (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
        (fun hc hecn =>
          TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
    have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
      have h1 := TcpLayerArrive.has_fin sg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
    -- the ACK check: recovery kept (SND.UNA = SND.MAX refutes the SACK entry)
    have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
      intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
    obtain ⟨cg, c3, hframe, -, -, hnodupC, hentry, _⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
        (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    have hkept : c2.congestion.recovery = c.congestion.recovery := by
      have hc3 : c3.recovery = c.congestion.recovery := by
        have e := congrArg congestion.Congestion.recovery (hnodupC (fun _ _ => hnodup_cond)).1
        exact e.trans hframe.2.2.1
      rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
      · rw [same]; exact hc3
      · exfalso
        have hlt := entered.2.2.1
        rw [pre.1, pre.2.1, hum] at hlt
        exact Nat.lt_irrefl _ hlt
    -- the ACK check: the ECN state
    obtain ⟨s1, s2, s3, ece, nsack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, -,
        hecev, hcall, hskip, hframe2, -, -, -, -, e2agr, -, hnodup3, hkeep3, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
    obtain ⟨hcut2, hnocut2, hece2, hhold2, -, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece e1ecn e1tim e1cong e1una e1max
        e1fin e1now e1rtt hecev hcall hskip
    have h32 : s3 = s2 := hnodup3 (fun _ hcond => by
      rw [hfin_u8] at hcond; exact Bool.noConfusion hcond.2.1)
    have hk : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s2 c2 := by
      rcases hkeep3 with (⟨k, -⟩ | k) | ⟨hcl, -⟩
      · rw [h32] at k; exact k
      · exfalso
        rw [h32] at k
        have h0 := k.2.2.2.1
        rw [hframe2.2.2.1] at h0
        have h1 := k.2.2.2.2
        rw [hkept, h0] at h1
        cases h1
      · rw [hfw2] at hcl; cases hcl
    have hecn2 : c2.ecn = s2.ecn := hk.1
    have hagr2 : c2.agreed.ecn = c.agreed.ecn := by rw [hk.2.2]; exact e2agr
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    -- the spec: SND.UNA kept
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have hnadv' : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
    have hnew_f : acksNew inc.agreed inc.proto x = false := by
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) env
        hiss_some hseg hack hgo hlift]
      exact decide_eq_false hnadv'
    have hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        (sndState inc.agreed inc.proto).una := by
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
      have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
        hiss_some).1
      rw [h1] at hlt_f ⊢
      cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
          le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
      | false => rfl
      | true =>
        simp only [hc, ↓reduceIte] at hlt_f
        have hlt_t := (Bool.and_eq_true_iff.mp hc).1
        rw [hlt_t] at hlt_f; cases hlt_f
    -- the row: SND.UNA kept (SND.UNA = SND.MAX before and after), the agreement
    have huna' : c'.send.una = c.send.una := by rw [hum', g_max, ← hum]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [hagr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    have hon2 : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [hagr2]
    have hact : x.d.action = .process := rfl
    have hes_eq : es = rs := by
      show burstEs x.t none none none false ++ rs = rs
      simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
    rw [hes_eq]
    -- `hquietRed`: a `<FIN>` takes no duplicate step and SND.UNA = SND.MAX no SACK entry, so
    -- without a cut the ACK check keeps cwnd (`same_ack_handle_ece_cong`), as does the tail
    have hcwK : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
        c'.congestion.cwnd = c.congestion.cwnd := by
      intro hnc
      have h2c := TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece_cong e1ecn e1cong
        e1una e1max e1fin hecev hcall hskip hnc
      have hc23 : c2.congestion = s3.congestion := by
        rcases hkeep3 with (⟨-, hc⟩ | k) | ⟨hcl, -⟩
        · exact hc
        · exfalso
          rw [h32] at k
          have h0 := k.2.2.2.1
          rw [hframe2.2.2.1] at h0
          have h1 := k.2.2.2.2
          rw [hkept, h0] at h1
          cases h1
        · rw [hfw2] at hcl; cases hcl
      rw [htk.congestion, hc23, h32, h2c]
    have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
        pc.cwnd = c.congestion.cwnd.val := by
      intro pc hpc
      obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hmatch0.cong_sync hft hestL
      rw [h0] at hpc
      cases hpc
      exact hcw
    -- the marker's facts (clause 11): a cut's marker is the data end, past ISS
    have hmk := quiet_marker_facts (c' := c') (t := c.now.val) (f := x.seg.header.flags) hfl
      (peerFin_iss_lt_dataEnd env hmatch0 (Or.inr (Or.inr (Or.inl hfw2))) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state))
      (fun hc => by rw [tc2, hecn2, (hcut2 hc).2])
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (rs := rs) (x := x)
      hmatch0 hft (by rw [hfw2]; intro h; cases h) (fun h => by rw [hestL] at h; cases h)
      (fun _ => hready) hact hsyn hun rfl
      (fun e he => Or.inl (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val _ e he))
      g_agr huna' g_max hfin' hiss_max ?_ hrb.ecn_off_quiet ?_
      (fun h => by rw [tc3, hecn2]; exact hhold2 h) ?_ (fun hntw => absurd htw_st hntw)
      g_iss (by rw [htw_st]; intro h; cases h) hmk.1 hmk.2
      (fun hp _ => TcpLayerTopDataGeneralGoSameAckFields.quietReaction_quietRed (u := none) rfl
        hcongL (fun hd hlt => absurd hlt (by
          rw [hcwK (of_decide_eq_false hd)]; exact Nat.lt_irrefl _)) hp)
    · -- ECN-Echo owed (RFC 3168 section 6.1.3)
      rw [tc4, hcex, hon2, hb, hecn2, hece2, ← hfl]
      try rfl
    · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
      · -- a `handle_ece` cut: the congestion record and `cwndReduced` (RFC 3168 section 6.1.2)
        right
        obtain ⟨hcw2, hru2⟩ := hcut2 hc
        have hru' : c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send := by
          rw [tc2, hecn2, hru2]
        have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
            c'.congestion.ssthresh = c.congestion.ssthresh ∧
            c'.ecn.reduced_until = c.ecn.reduced_until) := by
          rintro ⟨-, -, hru⟩
          apply hc.2
          right
          rw [← hru, hru']
        have hece : x.seg.header.flags.ece = true := by
          have hb0 := hc.1
          unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at hb0
          simp only [Bool.and_eq_true] at hb0
          show arv.segment.header.flags.ece = true
          rw [hfl, ← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]; exact hb0.2
        have hmk : ecnMayMark (proj (entries inc.log)) = true := hrb.ecn_may_mark hc
        refine ⟨[Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩], x.t, ?_, by rw [tc1, hecn2]; exact hcw2,
          by rw [hru']; exact TcpLayerTier1.eceDataEnd_le_max c.send, ?_⟩
        · show TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
            (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) = _
          unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
          simp only [hne, ↓reduceIte, decide_eq_true hc]
          rfl
        · unfold congestionSignal
          rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
            (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
          simp [hact, hece, hmk]
      · -- no cut: CWR debt and the marker kept, no `cwndReduced`
        left
        have hn := hnocut2 hc
        refine ⟨?_, by rw [tc1, hecn2, hn.1], by rw [tc2, hecn2, hn.1]⟩
        show proj (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))) = []
        unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        rw [decide_eq_false hc]
        split <;> rfl
    · -- TIME-WAIT turns the retransmission timer off (`seq.FAR`)
      intro _
      rw [htw_ent.retransmit]
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have h := c.timers.retransmit.hBounds
      simp at h
      omega
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) none
    (fun _ h => by cases h) hrq
    (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hfw2]; intro h; cases h) hmatch0 env offers)
    (fun _ h => by cases h)
    (fun _ _ uOff hu _ _ => by rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto _ hurg] at hu; cases hu)
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' (by rw [hunack']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun hntw => Or.inl (hntw_t hntw).2.1) (fun _ => htw_ent.retransmit) (fun _ => htw_ent.ack) htw_kao'
    (fun _ => hum') (fun hcl => by rw [htw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => burst_single (Or.inl ⟨rfl, quietReaction_single _ _ _ _⟩))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hfw2]; trivial)).2 hui with s | s | s | s <;>
        rw [hfw2] at s <;> cases s)
  obtain ⟨hearly_rows, _⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inr (Or.inr hfw2))
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hearly_rows]; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro _
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact htw_ex0
  refine ⟨?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' (by rw [hrep']) (peerFin_ring_of_eq hRows hslot hopen
      (hbuf_k.trans (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg _ _ hgo).1)
      hedge' (by omega))
    hearly_cap hearly_runs hirs' hedge' (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [htw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w htw_ex
    (fun hntw => absurd htw_st hntw) hut_v hidle_pos hidle_ex hwake_eq hftw hkam_wf hutm_wf
    hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch' (EcnHoldClock.of_time_wait htw_st)
    (fun hntw => absurd htw_st hntw)

theorem inRange32_shrinks_of_adv {u a m : Nat} (z : UInt32)
    (hadv : u < a) (hle : a ≤ m) (hfl : m - u ≤ 1073741826)
    (hin : TcpProtoSpec.inRange32 (UInt32.ofNat a) (UInt32.ofNat m - UInt32.ofNat a).toNat z = true) :
    TcpProtoSpec.inRange32 (UInt32.ofNat u) (UInt32.ofNat m - UInt32.ofNat u).toNat z = true := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hin ⊢
  let a32 := UInt32.ofNat a
  let u32 := UInt32.ofNat u
  have hadd_eq : ((z - a32).toNat + (a32 - u32).toNat) % 2 ^ 32 = (z - u32).toNat := by
    rw [UInt32.toNat_sub, UInt32.toNat_sub, UInt32.toNat_sub, Nat.mod_add_mod, Nat.add_mod_mod]
    have ha : a32.toNat < 2 ^ 32 := a32.toNat_lt
    have hu : u32.toNat < 2 ^ 32 := u32.toNat_lt
    exact (congrArg (· % 2 ^ 32) (by omega)).trans (Nat.add_mod_right _ (2 ^ 32))
  have hda : (a32 - u32).toNat = a - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_of_lt hadv) (by omega)
  have hdm : (UInt32.ofNat m - a32).toNat = m - a :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat hle (by omega)
  have hdu : (UInt32.ofNat m - u32).toNat = m - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_trans (le_of_lt hadv) hle) (by omega)
  have hz_a : (z - a32).toNat = (z.toNat + 4294967296 - a32.toNat) % 4294967296 := by
    have := a32.toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  have hz_u : (z - u32).toNat = (z.toNat + 4294967296 - u32.toNat) % 4294967296 := by
    have := u32.toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  rw [← hz_a, hdm] at hin
  rw [← hz_u, ← hadd_eq, hda, hdu, Nat.mod_eq_of_lt (by omega)]
  omega

theorem inRange32_of_lt_of_le {u a m : Nat}
    (hadv : u < a) (hlt : a < m) (hfl : m - u ≤ 1073741826) :
    TcpProtoSpec.inRange32 (UInt32.ofNat u) (UInt32.ofNat m - UInt32.ofNat u).toNat (UInt32.ofNat a) = true := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
  have h1 : (UInt32.ofNat a - UInt32.ofNat u).toNat = a - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_of_lt hadv) (by omega)
  have h2 : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (by omega) (by omega)
  have hz : (UInt32.ofNat a - UInt32.ofNat u).toNat =
      ((UInt32.ofNat a).toNat + 4294967296 - (UInt32.ofNat u).toNat) % 4294967296 := by
    have := (UInt32.ofNat u).toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  rw [← hz, h1, h2]; omega

theorem peerFin_est_adv_ack_stage {c c2 : conn.Conn Bf Rn}
    {agreed : Agreed} {proto : List Event} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c agreed proto rs0)
    (hnacked : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false ∨ c.state = .FinWait1)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2)) :
    c2.send.una = ack ∧ c2.send_cold.urgent = c.send_cold.urgent ∧
    (c2.timers.retransmit = seq.FAR ∨
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val ≤
        c2.timers.retransmit.val ∨
      ack = c.send.max) ∧
    (ack.val < c.send.max.val →
      c2.retrans.una_since = c.now ∧ c2.retrans.r1_advised = false ∧
      (c.idle = .On → c2.outstanding_since = c.now)) ∧
    c2.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active) ∧
    (c2.send.window = 0#u64 → c2.retrans.probe_since = seq.FAR) ∧
    (c.send.iss.val < c.send.una.val →
      TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c c2 ack ∧
      TcpLayerTopCloseArriveAckSpec.AckRttObservation mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps ack c2.rtt env.rtt_valid) := by
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨by omega, hack_le⟩
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, -, -, r_obs, -, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  -- `after_ack` keeps the stage row, or (FIN-WAIT-1, our FIN acknowledged) moves it to
  -- FIN-WAIT-2 rewriting only the state, the change flag and the idle deadlines.
  have hc2r : c2.timers.retransmit = r.timers.retransmit ∧ c2.retrans = r.retrans ∧
      c2.outstanding_since = r.outstanding_since ∧ c2.send_cold = r.send_cold ∧
      c2.send = r.send ∧ c2.karn = r.karn ∧ c2.rtt = r.rtt := by
    rcases hnacked with hn | hfw1
    · rw [(r_after.1 hn).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · rw [(r_after.1 hfa).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨-, hoff, hon⟩ := r_after.2.1 hfa hfw1
      cases hidle : r.idle with
      | Off => rw [hoff hidle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, heq, -, -⟩ := hon hidle
        rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hk_rt, hk_retrans, hk_os, hk_cold, hk_send, hk_karn, hk_rtt⟩ := hc2r
  have hk_conn : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 r := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [hk_rtt]
  obtain ⟨⟨_, _, _, r_rt, r_lt, r_uact⟩, -, -, r_probe⟩ := r_adv hadv
  obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hurg2, -⟩ := hin2' hrange
  refine ⟨by rw [huna2]; simp [hadv], hurg2, ?_, ?_, by rw [hk_cold]; exact r_uact,
    by rw [hk_send, hk_retrans]; exact r_probe, fun hsa => ?_⟩
  · rw [hk_rt, hk_conn]
    rcases r_rt with h1 | h2 | ⟨hfull, -, -, -⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr hfull)
  · intro hlt; obtain ⟨h1, h2, h3⟩ := r_lt hlt; rw [hk_retrans, hk_os]; exact ⟨h1, h2, h3⟩
  · unfold TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn
    rw [hk_karn, hk_rtt]
    exact r_obs hsa hadv

/-- The reaction list a leaf pins on an advancing ACK: none outside a SACK entry, the
entry's loss reaction (`entryReaction`) in one. Every entry is a reaction at the arrival's time
and none is an RTT sample. -/
theorem pinned_reactions {c c2 c' : conn.Conn Bf Rn} {ack : U64} {t : Nat} {red : Bool}
    {rs : List (Entry Msg)}
    (hpin : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack → rs = [])
    (hpinE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      rs = TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t red) :
    ∀ e ∈ rs, (Reaction e ∧ e.time = t) ∧ e.isRtt = false := by
  by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · rw [hpinE hent]
    intro e he
    simp only [TcpLayerTopDataGeneralGoAdvCongCc.entryReaction, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)), rfl⟩, rfl⟩
    · exact ⟨⟨Or.inr (Or.inl ⟨_, _, rfl⟩), rfl⟩, rfl⟩
    · cases red
      · simp [TcpLayerTopDataProcBurst.optCwnd] at he
      · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
        subst he
        exact ⟨⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), rfl⟩, rfl⟩
  · rw [hpin hent]
    intro e he
    cases he

#print axioms pinned_reactions

/-- The pre-entry congestion record the ACK check keeps (`recovery_exit`): the values just
before `enter_sack_recovery` on an advancing ACK that takes the SACK entry. -/
def exitCong (c2 : conn.Conn Bf Rn) : Option CongestionVars :=
  c2.recovery_exit.map fun r => ⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩

/-- The congestion record a peer-`<FIN>` arrival's burst carries: the ACK check's values on an
advancing ACK that takes no SACK entry; on an advancing ACK that takes it, the values just
before the entry (`recovery_exit`, ahead of the new episode's `lossDetected`: RULING
2026-11-29 10:47:51); none on an ACK that does not advance. -/
def pinCong (c c2 c' : conn.Conn Bf Rn) (ack : U64) : Option CongestionVars :=
  if c.send.una.val < ack.val then
    if TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then exitCong c2
    else some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  else none

/-- Whether that burst carries `cwndReduced`: the ECN-Echo cut on an advancing ACK that takes no
SACK entry (`handle_ece`, RFC 3168 section 6.1.2), never otherwise (the cut then travels in the
reaction list). -/
def pinCwndRed (c c2 : conn.Conn Bf Rn) (ack : U64) (sg : arrive.Seg) : Bool :=
  if c.send.una.val < ack.val ∧ ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) else false

/-- The reaction list after the burst: the SACK entry's loss reaction when the ACK check enters
recovery, nothing on another advancing ACK, the same-ACK quiet reaction on an ACK that does not
advance. -/
def pinReaction (c c2 c' : conn.Conn Bf Rn) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    List (Entry Msg) :=
  if TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg)
  else if c.send.una.val < ack.val then []
  else TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))

/-- The fixed witnesses `pinCong`, `pinCwndRed`, `pinReaction`: every reaction is one at `t` and
no RTT sample, and they take the values the leaves pinned case by case. -/
theorem pin_facts {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t : Nat} :
    (∀ e ∈ pinReaction c c2 c' ack sg t, (Reaction e ∧ e.time = t) ∧ e.isRtt = false) ∧
    (c.send.una.val < ack.val → ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      pinCong c c2 c' ack = some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩ ∧
      pinCwndRed c c2 ack sg = decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) ∧ pinReaction c c2 c' ack sg t = []) ∧
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      (c.send.una.val < ack.val → pinCong c c2 c' ack = exitCong c2) ∧ pinCwndRed c c2 ack sg = false ∧
      pinReaction c c2 c' ack sg t =
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg)) ∧
    (¬ c.send.una.val < ack.val → pinCong c c2 c' ack = none ∧ pinCwndRed c c2 ack sg = false) := by
  refine ⟨?_, fun hA hE => ?_, fun hE => ?_, fun hA => ?_⟩
  · by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · have heq : pinReaction c c2 c' ack sg t =
          TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed c c2 sg) := by
        unfold pinReaction; exact ite_eq_left hE
      exact pinned_reactions (c := c) (c2 := c2) (ack := ack) (fun h => absurd hE h) (fun _ => heq)
    · by_cases hA : c.send.una.val < ack.val
      · have heq : pinReaction c c2 c' ack sg t = [] := by
          unfold pinReaction; rw [ite_eq_right hE, ite_eq_left hA]
        rw [heq]; intro e he; cases he
      · have heq : pinReaction c c2 c' ack sg t =
            TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
          unfold pinReaction; rw [ite_eq_right hE, ite_eq_right hA]
        rw [heq]
        intro e he
        have hq := TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet _ _ _ _ e he
        refine ⟨⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction hq,
          TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time _ _ _ _ e he⟩, ?_⟩
        rcases hq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold pinCong; rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hE)]
    · unfold pinCwndRed; exact ite_eq_left ⟨hA, hE⟩
    · unfold pinReaction; rw [ite_eq_right hE, ite_eq_left hA]
  · refine ⟨fun hA => ?_, ?_, ?_⟩
    · unfold pinCong; rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hE)]
    · unfold pinCwndRed; exact ite_eq_right (fun h => h.2 hE)
    · unfold pinReaction; exact ite_eq_left hE
  · refine ⟨?_, ?_⟩
    · unfold pinCong; exact ite_eq_right_of_eq_false _ _ (eq_false hA)
    · unfold pinCwndRed; exact ite_eq_right (fun h => hA h.1)

/-- The SACK entry's reaction on a peer-`<FIN>` arrival at SEG.ACK = SND.UNA is the loss suffix
`same_ack_sack_entry_step` reasons about: the FIN tail keeps the ACK check's send and congestion
state (`FinTailKeep`), and SND.UNA does not move. -/
theorem peerFin_entryReaction_eq_lossSuffix {c c2 c' : conn.Conn Bf Rn} {t : Nat} {red : Bool}
    (huna : c'.send.una = c.send.una) (hcong : c'.congestion = c2.congestion) :
    TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t red =
      TcpLayerTopDataGeneralGoReact.lossSuffix c c2 t red := by
  unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataGeneralGoReact.lossSuffix
  rw [huna, hcong, TcpLayerTopDataProcBurst.optEntry_some]
  rfl

private theorem peerFin_u32_val_lt (x : U32) : x.val < 4294967296 := by
  have := x.hBounds; scalar_tac

/-- **Whether a non-advancing peer `<FIN>` takes the pinned SACK entry** (`advEntered`). On
`SEG.ACK ≤ SND.UNA` the ACK check enters SACK recovery only at SEG.ACK = SND.UNA from outside
fast recovery (`same_ack_congestion`'s entry disjunct, `SackEntryCong`); a `<FIN>` is no
duplicate the duplicate stage counts, so that stage keeps the recovery state. A row already in
fast recovery has SND.UNA at most `recover` (`FastUnaLe`: a full ACK ends fast recovery, RFC 6582
section 3.2 step 3), so the ACK cannot pass `recover`. Hence `advEntered` holds exactly when the
ACK check changed the recovery state, and then SEG.ACK = SND.UNA. -/
theorem peerFin_nonAdv_entered {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfu : TcpLayerTopRowReads.FastUnaLe c)
    (hfin : ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val) :
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery ≠ c.congestion.recovery ∧ ack = c.send.una) ∧
    (¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery = c.congestion.recovery) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnod, hentry, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery :=
    (congrArg congestion.Congestion.recovery (hnod (fun _ _ => hnodup_cond)).1).trans hframe.2.2.1
  rcases hentry with ⟨same, -⟩ | ⟨r3, hua, pre, sec, -⟩
  · have hk : c2.congestion.recovery = c.congestion.recovery := by rw [same]; exact hc3
    refine ⟨fun hE => ?_, fun _ => hk⟩
    have hcF : c.congestion.recovery = .Fast := hk.symm.trans hE.1
    exact absurd ⟨hcF, Nat.le_trans hle (hfu hft hcF)⟩ hE.2
  · obtain ⟨enone, -, -, -, efast, -⟩ := id sec
    have hcN : c.congestion.recovery = .None := by rw [← hc3, ← pre.2.2.2.1]; exact enone
    refine ⟨fun _ => ⟨(by rw [efast, hcN]; intro h; cases h), hua⟩, fun hn => absurd ⟨efast, ?_⟩ hn⟩
    rintro ⟨h, -⟩
    rw [hcN] at h
    cases h

/-- The burst of a same-ACK arrival that takes the SACK entry: no RTT sample, no congestion
record, no `cwndReduced` (they travel in the entry's reaction): only the urgent report. -/
theorem peerFin_burstEs_entry (t : Nat) (optUrg : Option Nat) :
    burstEs t none optUrg none false =
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) t (.urgent n)) := by
  cases optUrg <;> rfl

/-- The pinned reaction records at most one congestion state. -/
theorem pinReaction_single {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t : Nat} :
    ((pinReaction c c2 c' ack sg t).filter Entry.isCongestion).length ≤ 1 := by
  unfold pinReaction
  split_ifs
  · unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction
    cases pinEntryRed c c2 sg <;> exact Nat.le_of_eq rfl
  · simp
  · exact quietReaction_single _ _ _ _

/-- The pinned burst and reaction record at most one congestion state off an advancing SACK
entry: a congestion record in the burst (`pinCong`, an advancing ACK without SACK entry)
comes with no reaction. (An advancing SACK entry records two: the pre-entry values and the
entry's.) -/
theorem pin_single {c c2 c' : conn.Conn Bf Rn} {ack : U64} {sg : arrive.Seg} {t t' : Nat}
    {optRtt optUrg : Option Nat} {emit : Bool}
    (hne : c.send.una.val < ack.val → ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    ((burstEs t optRtt optUrg (pinCong c c2 c' ack) emit ++ pinReaction c c2 c' ack sg t').filter
      Entry.isCongestion).length ≤ 1 := by
  apply burst_single
  by_cases hA : c.send.una.val < ack.val
  · right
    unfold pinReaction
    simp only [hne hA, hA, ↓reduceIte]
    rfl
  · left
    refine ⟨by unfold pinCong; exact ite_eq_right_of_eq_false _ _ (eq_false hA), pinReaction_single⟩

/-- **No CUBIC epoch after an advancing SACK entry on a peer-`<FIN>` arrival** past our SYN
(`adv_entry_epoch_off`, the row's own `cubic_sync`): so the pinned burst records one congestion
state wherever `cubic_sync` reads it. -/
theorem peerFin_adv_entry_epoch {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    c2.cc.cubic.epoch_active = false := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnsr : c.state ≠ .SynReceived := (open_data_state_ne hopen).2.2.2.1
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hopen).2.1
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (outside (by omega)).1
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_epoch_off
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
    hnsr hntw hiu env.next_lim env.send_shift hgo hlift hadv hrange.2 env.cold
    (fun hF => by
      have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      have := env.max_lim; have := hsaved hF; have := hrange.2
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega)
    (fun e => ⟨(hmatch0.cubic_sync hft hntw e).2.1, (hmatch0.cubic_sync hft hntw e).2.2.1⟩) hent

#print axioms peerFin_adv_entry_epoch

/-- SND.UNA of the spec after a non-advancing peer arrival (SEG.ACK ≤ SND.UNA) is the one before
(`peerFin_go_acks_new`: the ACK acknowledges nothing new; `una_snoc_process`). -/
theorem peerFin_nonAdv_una_kept {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc) (hft : HasFourTuple c.state)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    (sndState inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)])).una =
      (sndState inc.agreed inc.proto).una := by
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft hiss_max).1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process ceHon q samp) =
      false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have hlt_f : lt32 (sndState inc.agreed inc.proto).una
      (sndState inc.agreed (inc.proto ++
        [.received (openRx c c.now.val bts arv .process ceHon q samp)])).una = false := hnew_f
  have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto
    (openRx c c.now.val bts arv .process ceHon q samp) rfl hack hiss_some).1
  rw [h1] at hlt_f ⊢
  cases hc : (lt32 (sndState inc.agreed inc.proto).una
      (openRx c c.now.val bts arv .process ceHon q samp).seg.header.ack &&
      le32 (openRx c c.now.val bts arv .process ceHon q samp).seg.header.ack
        (sndState inc.agreed inc.proto).nxt) with
  | false => rfl
  | true =>
    simp only [hc, ↓reduceIte] at hlt_f
    have hlt_t := (Bool.and_eq_true_iff.mp hc).1
    rw [hlt_t] at hlt_f; cases hlt_f

#print axioms peerFin_nonAdv_una_kept

/-- **`RowMatchesInc.ecn_sync` of the processed row on a non-advancing peer-`<FIN>` arrival**
(SEG.ACK ≤ SND.UNA) on ESTABLISHED, FIN-WAIT-1 or CLOSE-WAIT, at the fixed reaction `pinReaction`
(TIME-WAIT turns the retransmission timer off, `htwFar`). The ACK check is the shared same-ACK walk (`same_ack_ecn_walk`:
`handle_ece`, then no duplicate step since the segment carries a `<FIN>`, then the SACK check);
the tail takes the CE and `<CWR>` steps (`hecn'`, `tailEcnCe`). Outside a SACK entry the reaction
is the same-ACK quiet one (`same_ack_ecn_sync_open`; a cut records the congestion values and
`cwndReduced`, RFC 3168 section 6.1.2, its signal read from `hmay`). In a SACK entry (RFC 6675
section 5, `advEntered`; native `accept_ack` enters SACK recovery on `una <= ack`) the reaction is
the entry's loss reaction `entryReaction` and `adv_entry_ecn_sync_row` reads the ECN state: with ECN
on the entry owes CWR and sets `reduced_until` to SND.MAX (`EcnEntry`, `sackEntryEcn`), a
`handle_ece` cut before it sets the data end; `pinEntryRed` records `cwndReduced` exactly then. A cut
at one segment holds the timer and arms it at now + RTO (`same_ack_handle_ece`). -/
theorem peerFin_nonAdv_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .CloseWait)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hfinx : x.seg.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hagr : c'.agreed = c.agreed)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hfinS : c'.send.fin = c.send.fin) (hrtt : c'.rtt = c.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (htwFar : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (sent : c.send.iss.val < c.send.max.val)
    (hestL : established inc.agreed inc.proto = true)
    (hestX : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      ecnMayMark (proj (entries inc.log)) = true)
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val)
    (hfastle : TcpLayerTopRowReads.FastUnaLe c)
    (hcong : c'.congestion = c2.congestion) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: pinReaction c c2 c' ack sg c.now.val)) := by
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hnadv
  have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfinx)
  -- the tail: the CE and `<CWR>` steps on the ACK check's ECN state
  obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce
  rw [← hecn'] at tc1 tc2 tc3 tc4
  -- the ACK check: `handle_ece`, no duplicate step (a `<FIN>`), the SACK check
  obtain ⟨s1, s2, s3, ece, nsack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, -,
      hecev, hcall, hskip, hframe2, -, e2max, -, -, e2agr, -, hnodup3, hkeep3, hmono2, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      hopen hgo hlift hle
  obtain ⟨hcut2, hnocut2, hece2, hhold2, -, hfloor2⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece e1ecn e1tim e1cong e1una e1max
      e1fin e1now e1rtt hecev hcall hskip
  have h32 : s3 = s2 := hnodup3 (fun _ hcond => by
    rw [hfin_u8] at hcond; exact Bool.noConfusion hcond.2.1)
  -- a SACK entry (`advEntered`) with ECN on leaves the marker at SND.MAX (`sackEntryEcn`,
  -- arrive.rs `enter_sack_recovery`): without the entry the SACK check keeps fast recovery as
  -- `handle_ece` left it (no duplicate step, a `<FIN>`), and a row already in fast recovery has
  -- SND.UNA, so SEG.ACK, at or below `recover` (`FastUnaLe`), which `advEntered` excludes
  have hmarker : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack → c.agreed.ecn = .On →
      c2.ecn.reduced_until = c.send.max := by
    intro hE hon
    rcases hkeep3 with (⟨-, kr⟩ | k) | ⟨hcl, -⟩
    · exfalso
      rw [h32] at kr
      have hfast : c.congestion.recovery = .Fast := by
        rw [← hframe2.2.2.1, ← congrArg congestion.Congestion.recovery kr]; exact hE.1
      exact hE.2 ⟨hfast, Nat.le_trans hle (hfastle hft hfast)⟩
    · rw [h32] at k
      obtain ⟨ke, -, -, -, -⟩ := k
      have hag : s2.agreed.ecn = .On := e2agr.trans hon
      have hke : c2.ecn = { s2.ecn with cwr_owed := true, reduced_until := s2.send.max } := by
        rw [ke, hag]; rfl
      rw [hke]; exact e2max
    · exfalso
      rcases hst with h0 | h0 | h0 <;> rw [h0] at hcl <;> cases hcl
  -- the ECN state the SACK check leaves: `s2`'s, or the entry's marker with ECN on
  have hc2 : c2.ecn.ece_owed = s2.ecn.ece_owed ∧ c2.ecn.timer_hold = s2.ecn.timer_hold ∧
      c2.timers.retransmit = s2.timers.retransmit ∧ c2.agreed.ecn = c.agreed.ecn ∧
      ((c2.ecn.cwr_owed = s2.ecn.cwr_owed ∧ c2.ecn.reduced_until = s2.ecn.reduced_until) ∨
        (c.agreed.ecn = .On ∧ c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max ∧
          c.congestion.recovery = .None ∧ c2.congestion.recovery = .Fast)) := by
    rcases hkeep3 with (⟨k, -⟩ | k) | ⟨hcl, -⟩
    · rw [h32] at k
      obtain ⟨ke, kr, ka⟩ := k
      exact ⟨by rw [ke], by rw [ke], kr, by rw [ka]; exact e2agr,
        Or.inl ⟨by rw [ke], by rw [ke]⟩⟩
    · rw [h32] at k
      obtain ⟨ke, kr, ka, kn, kf⟩ := k
      have hrec : c.congestion.recovery = .None := by rw [← hframe2.2.2.1]; exact kn
      have hag : s2.agreed.ecn = c.agreed.ecn := e2agr
      cases hon : c.agreed.ecn with
      | Off =>
        rw [hon] at hag
        have hke : c2.ecn = s2.ecn := by rw [ke, hag]; rfl
        exact ⟨by rw [hke], by rw [hke], kr, by rw [ka, hag], Or.inl ⟨by rw [hke], by rw [hke]⟩⟩
      | On =>
        rw [hon] at hag
        have hke : c2.ecn = { s2.ecn with cwr_owed := true, reduced_until := s2.send.max } := by
          rw [ke, hag]; rfl
        exact ⟨by simp only [hke], by simp only [hke], kr, by rw [ka, hag],
          Or.inr ⟨rfl, by simp only [hke], by simp only [hke]; exact e2max, hrec, kf⟩⟩
    · exfalso
      rcases hst with h0 | h0 | h0 <;> rw [h0] at hcl <;> cases hcl
  obtain ⟨hce2, hho2, hrt2, hagr2, hsplit⟩ := hc2
  have hon2 : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [hagr2]
  have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
    rw [hagr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed) := by
    rw [tc4, hcex, hon2, hb, hce2, hece2, ← hfl]
  have hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun h => by
    rw [tc3, hho2]; exact hhold2 h
  have hmono : c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val := by
    intro h
    by_cases htw : c'.state = .TimeWait
    · -- TIME-WAIT turns the retransmission timer off (`seq.FAR`)
      rw [htwFar htw]
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hbd := c.timers.retransmit.hBounds
      simp at hbd
      omega
    · rw [hrt' htw, hrt2]; exact hmono2 h
  -- a cut at one segment holds the timer and arms it at now + RTO
  have hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) := by
    intro hntw' hecex hon hng hcw
    have hbk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hecex]
    have hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := ⟨hbk, hng⟩
    obtain ⟨hh, hr, -⟩ := hfloor2 hc hcw
    have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val =
        min (c.now.val + c.rtt.rto.val) seq.FAR.val := by
      rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
        TcpLayerTopDataGeneralGo.connRtoU64_val_far]
      by_cases fits : c.rtt.rto.val ≤ seq.FAR.val
      · rw [Nat.min_eq_left fits]
      · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
          Nat.min_eq_right (Nat.le_add_left _ _),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_ge fits) (Nat.le_add_left _ _))]
    refine ⟨by rw [tc3, hho2]; exact hh, ?_⟩
    rw [hsat] at hr
    rw [hrt' hntw', hrt2]
    exact_mod_cast hr
  by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- the SACK entry: the loss reaction, the ECN state through `adv_entry_ecn_sync_row`
    have hpinR : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) := by
      unfold pinReaction; exact ite_eq_left hE
    rw [hpinR]
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries inc.log ++ Entry.received x m :: [])).rto ≤ (c'.rtt.rto.val : Rat) := by
      rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (.received x m) hestL trivial, hrtt]
      exact ((hm.rto_sync hft).1)
    refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_entry_ecn_sync_row (es0 := [])
      (red := pinEntryRed c c2 sg) (t0 := c.now.val) (lost := UInt32.ofNat c'.send.una.val)
      (cv0 := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      hm hft hntw (Or.inl hestL) hact hsyn hxt (fun _ he => by cases he) hagr hmax sent hece hoff
      ?_ hhold (fun _ h => hmono h) hrto0 (fun hntw' hecex hon hng hcw => by rw [hrtt]; exact hfloor hntw' hecex hon hng hcw)
      hiss hsyn' (fun hon => by
        -- the entry's marker is SND.MAX (`hmarker`)
        rw [tc2, hmarker hE hon]
        have hde := TcpLayerTier1.eceDataEnd_le_max c'.send
        have hmv : c'.send.max.val = c.send.max.val := by rw [hmax]
        exact Nat.max_le.mpr ⟨by omega, by omega⟩)
    cases hr : pinEntryRed c c2 sg
    · -- no reduction recorded: no cut and no entry marker, so CWR and the marker are kept
      have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
        intro hc
        unfold pinEntryRed at hr
        rw [decide_eq_true hc, Bool.true_or] at hr
        cases hr
      obtain ⟨hk1, -⟩ := hnocut2 hnc
      rcases hsplit with ⟨a1, a2⟩ | ⟨hon, hcw2, hru2, -, -⟩
      · exact Or.inl ⟨rfl, by rw [tc1, a1, hk1], by rw [tc2, a2, hk1]⟩
      · exfalso
        unfold pinEntryRed at hr
        have hon' : ecnOn c = true := by simp [ecnOn, hon]
        rw [decide_eq_false hnc, hon', hcw2, decide_eq_true hru2] at hr
        simp at hr
    · -- the reduction recorded: a `handle_ece` cut, the entry's marker, or a marker already there
      refine Or.inr ⟨rfl, ?_⟩
      rcases hsplit with ⟨a1, a2⟩ | ⟨-, hcw2, hru2, -, -⟩
      · by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
        · obtain ⟨b1, b2⟩ := hcut2 hc
          exact ⟨by rw [tc1, a1, b1], Or.inl (by rw [tc2, a2, b2])⟩
        · unfold pinEntryRed at hr
          rw [decide_eq_false hc, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hr
          obtain ⟨⟨-, hcw2⟩, hru2⟩ := hr
          refine ⟨by rw [tc1]; exact hcw2, Or.inr (by rw [tc2]; exact hru2)⟩
      · exact ⟨by rw [tc1]; exact hcw2, Or.inr (by rw [tc2]; exact hru2)⟩
  · -- no SACK entry: the same-ACK quiet reaction
    have hpinR : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
      unfold pinReaction; rw [ite_eq_right hE, ite_eq_right hnadv]
    rw [hpinR]
    have hkeep : c2.ecn.cwr_owed = s2.ecn.cwr_owed ∧ c2.ecn.reduced_until = s2.ecn.reduced_until := by
      rcases hsplit with h | ⟨-, -, -, hrec, hfast⟩
      · exact h
      · exfalso
        apply hE
        refine ⟨hfast, fun h => ?_⟩
        rw [hrec] at h
        cases h.1
    -- the marker's facts (clause 11): a cut's marker is the data end, past ISS
    have hmk := quiet_marker_facts (t := c.now.val) hfl
      (peerFin_iss_lt_dataEnd env hm hopen hfiniss hfinmax)
      (fun hc => by rw [tc2, hkeep.2, (hcut2 hc).2])
    -- `hquietRed`: a `<FIN>` takes no duplicate step and no SACK entry here, so without a cut the
    -- ACK check keeps cwnd (`same_ack_handle_ece_cong`) and the tail keeps it (`hcong`): no drop
    have hcwK : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
        c'.congestion.cwnd = c.congestion.cwnd := by
      intro hnc
      have h2c := TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece_cong e1ecn e1cong
        e1una e1max e1fin hecev hcall hskip hnc
      have hc23 : c2.congestion = s3.congestion := by
        rcases hkeep3 with (⟨-, hc⟩ | k) | ⟨hcl, -⟩
        · exact hc
        · exfalso
          apply hE
          rw [h32] at k
          refine ⟨k.2.2.2.2, fun h => ?_⟩
          have hn : c.congestion.recovery = .None := by rw [← hframe2.2.2.1]; exact k.2.2.2.1
          rw [hn] at h
          cases h.1
        · exfalso
          rcases hst with h0 | h0 | h0 <;> rw [h0] at hcl <;> cases hcl
      rw [hcong, hc23, h32, h2c]
    have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
        pc.cwnd = c.congestion.cwnd.val := by
      intro pc hpc
      obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hm.cong_sync hft hestL
      rw [h0] at hpc
      cases hpc
      exact hcw
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (x := x)
      hm hft hntw (fun h => by rw [hestL] at h; cases h) (fun _ => hestX) hact hsyn hun hxt
      (fun e he => Or.inl (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val _ e he))
      hagr huna hmax hfinS sent hece hoff ?_ hhold hmono hfloor hiss hsyn' hmk.1 hmk.2
      (fun hp _ => TcpLayerTopDataGeneralGoSameAckFields.quietReaction_quietRed (u := none) rfl
        hcongL (fun hd hlt => absurd hlt (by
          rw [hcwK (of_decide_eq_false hd)]; exact Nat.lt_irrefl _)) hp)
    by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · -- a `handle_ece` cut: the congestion record and `cwndReduced` (RFC 3168 section 6.1.2)
      right
      obtain ⟨hcw2, hru2⟩ := hcut2 hc
      have hru' : c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send := by
        rw [tc2, hkeep.2, hru2]
      have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
          c'.congestion.ssthresh = c.congestion.ssthresh ∧
          c'.ecn.reduced_until = c.ecn.reduced_until) := by
        rintro ⟨-, -, hru⟩
        apply hc.2
        right
        rw [← hru, hru']
      have hecex : x.seg.header.flags.ece = true := by
        have hb0 := hc.1
        unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock at hb0
        simp only [Bool.and_eq_true] at hb0
        rw [hfl, ← TcpLayerTopDataGeneralGoSameAckFields.ece_bit]; exact hb0.2
      have hmk : ecnMayMark (proj (entries inc.log)) = true := hmay hc
      refine ⟨[Entry.congestion c.now.val ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩], c.now.val, ?_, by rw [tc1, hkeep.1]; exact hcw2,
        by rw [hru']; exact TcpLayerTier1.eceDataEnd_le_max c.send, ?_⟩
      · unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        simp only [hne, ↓reduceIte, decide_eq_true hc]
        rfl
      · unfold congestionSignal
        rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
        simp [hact, hecex, hmk]
    · -- no cut: CWR debt and the marker kept, no `cwndReduced`
      left
      have hn := hnocut2 hc
      refine ⟨?_, by rw [tc1, hkeep.1, hn.1], by rw [tc2, hkeep.2, hn.1]⟩
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      rw [decide_eq_false hc]
      split <;> rfl

#print axioms peerFin_nonAdv_ecn_sync

/-- **Discharged `Established → CloseWait` advancing-ACK bare in-order `<FIN>` `ProcRowOk`**:
discharges ALL 34 outer `ProcRowOk` fields + **55/59 `RowMatchesInc` fields** (`urgent_sync`,
`retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend` from `rto_sync`, `alive_sync` from
`hpr_off` + `hzwp`, `owed_sync` from the owed ACK's serial window, `ts_sync`, all 5 receive
fields, `snd_sync`, `state_sync`, `no_pending_obl`), and `ecn_sync` in and outside a SACK entry into
recovery (`peerFin_adv_ecn_sync`, `peerFin_entry_ecn_sync`, with the leaf's witnesses fixed there),
`rto_sync` from the run's own sample (`advancing_ack_rto_sync`) and `karn_sync` from the ACK
stage's marker (`advancing_ack_karn_received`, or cleared by the sample), leaving only
`AdvReactionOk`, `ReactionStep`, `cong_sync`, and `hpr_off` (`hzwp` from `proc_zwp`). -/
theorem peerFin_est_bare_adv_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established) (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs ∧
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc') :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  obtain ⟨hreact, hstep, hcong'⟩ := hleaf
  obtain ⟨hrs_all, hpin0, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hpin := hpin0 hadv
  have hpinE := fun (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hadv) (hpinE0 hE).2
  clear hpin0 hpinE0
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false :=
    fun e he => (hrs_all e he).2
  clear hrs_all
  have hsingle0 : c'.cc = c2.cc → c.send.iss.val < c.send.una.val →
      c'.cc.cubic.epoch_active = true → ∀ (t : Nat) (o u : Option Nat),
      ((burstEs t o u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
        pinReaction c c2 c' ack sg c.now.val).filter Entry.isCongestion).length ≤ 1 :=
    fun hcc hiu' hact _ _ _ => pin_single (fun hA hE => by
      have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env hopen hiu' hgo hlift hA hE
      rw [← hcc, hact] at h0
      cases h0)
  generalize pinReaction c c2 c' ack sg c.now.val = rs at hstep hcong' hrs hrs_nortt hpin hpinE hsingle0
  generalize pinCwndRed c c2 ack sg = emitCwndRed at hreact hstep hcong' hpin hpinE hsingle0
  generalize pinCong c c2 c' ack = optCong at hreact hstep hcong' hpin hpinE hsingle0
  refine ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, ?_⟩
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es2 : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
    TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
  let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
    simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
  have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_react : ∀ e ∈ es2, ReactEntry e := by
    rw [hes2_eq]; exact burstEs_react hrs
  have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
    rw [hes2_eq]; exact burstEs_nortt hrs_nortt
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', hrfin',
      hearly0, hrep', hgen, hends', _, _, hnow', _, _, hrq, _, _, _, _, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcw_st, _, _, _, hst_sync, _, _⟩ :=
    peerFin_est_bare_state_sync hrel hR hRows hslot hcs_nm hmatch0 env hest hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack', htw_kao', hon_pr, hpa_eq⟩ :=
    peerFin_bare_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inl hest) hfresh
      hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
      samp hready (fun h => by rw [hest] at h; cases h) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by rw [hfin_none] at hs; cases hs
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  -- Extract ACK-stage `AdvanceUnaTimers` facts via `peerFin_est_adv_ack_stage`!
  obtain ⟨huna2, hurg2, r_rt, r_lt, r_uact, r_probe, -⟩ :=
    peerFin_est_adv_ack_stage env (Or.inl (by simp [hfin_none])) hlift hadv hack_le hgo
  have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
  -- The ACK stage's sample and Karn marker, kept by the `<FIN>` tail (`FinTailKeep`).
  obtain ⟨-, -, -, -, -, -, -, -, hagr2, -, hobs⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback (row := c2)
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv rfl
  -- `rto_sync`: the run's own sample (`rttOf`), then reactions without a sample
  -- (`advancing_ack_rto_sync`); the containment is the old row's `RowRecovery.rto_est_sync`.
  obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
        TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg.stamps ack c'.rtt env.rtt_valid := by
      rw [htk.rtt]; exact (hobs hiu).2
    rw [hes_split]
    refine And.imp id (fun h _ => h) ?_
    exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
      hmatch0 hft hestL hready hes2_react hes2_nortt observed htv
      (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
      (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
  -- `karn_sync` (RFC 6298 section 3): a marker the run clears with Timestamps off is covered by
  -- this ACK, so the run takes its sample, the first reaction entry; otherwise the marker and its
  -- history are the old row's (`advancing_ack_karn_received`), as `close_go_karn_sync_adv`.
  have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← hagr2, ← htk.agreed]; exact hcl.1
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inl hest) hiu hadv hack_le hlift hgo
      have hcov : c.karn.seq.val ≤ ack.val := by
        by_contra hlt
        have h1 : c'.karn.active = true := by
          rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
        rw [hcl.2.1] at h1; cases h1
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
          rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
        rw [hnow]; omega
      have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
        TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
          (by rw [hcs_nm]; simp)
      obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
      have hsent : c.karn.sent_at.val ≤ c.now.val := by
        rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
      have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
      simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent, and_self,
        ↓reduceIte, Option.map_some] at hsome
      obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
      exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
        hcl.2.1 hes (j := 0) (t := x.t) (delay := d) (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
    · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
        (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
        (Nat.le_of_lt hadv) g_max (by rw [htk.agreed, hagr2])
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl)
        hes
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
      huna_eq] at h1
    exact h1
  -- `urgent_sync` (unconditional via `advancing_ack_urgent_sync`)
  have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft (Or.inl hfin_none)
      env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft) hiu hadv
      hack_le huna_rx hes g_iss (by rw [htk.send_cold]; exact hurg2)
      (by rw [htk.send_cold]; exact r_uact)
  obtain ⟨hearly_rows, hout_since⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inl hest)
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  -- `retrans_sync` (unconditional via `advancing_ack_retrans_sync` when `ack < max`, vacuous when `ack = max`)
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hlt_m : ack.val < c.send.max.val
    · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
      have hmoved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        have h1 : acksNew inc.agreed inc.proto x = true := by
          rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack hgo hlift]
          exact decide_eq_true hadv
        unfold acksNew at h1
        rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
        simp only [bne_iff_ne, ne_eq]
        intro heq; rw [heq] at h1; omega
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
        (by rw [g_iss, huna_eq]; omega)
        (by rw [g_max, huna_eq]; have := env.flight_le; omega)
        hntw' hack rfl
        (by rw [htk.retrans, hru]; rfl)
        (by rw [htk.retrans]; exact hrr1)
        (fun hon => by
          have hon0 : c.idle = .On := by rw [← hidle']; exact hon
          rw [hout_since, htk.retrans, hru]; exact hros hon0)
        (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
    · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
  -- `last_send_rto` (unconditional via `advancing_ack_last_send_rto`)
  have hstill : ∀ z, outstanding (sndState inc.agreed
      (procInc inc (Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
      outstanding (sndState inc.agreed inc.proto) z = true := by
    intro z hz
    rw [proto_procInc] at hz
    have hws' : CwndOnly (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
      rw [← hes_split]; exact cwndOnly_proj hes
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
    have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).nxt = (sndState inc.agreed inc.proto).nxt :=
      ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack (by rw [hss0.1]; rfl)).2.1,
       (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack (by rw [hss0.1]; rfl)).2.2⟩
    unfold outstanding at hz ⊢
    obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
    rw [hss_r.1] at his
    rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
    rw [hss0.2.1, hss0.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hack_le env.flight_le hin⟩
  have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hready hes2_react
      hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
  -- `retrans_timer_ge_lastSend` (unconditional from `hrto'` via `advancing_ack_retrans_timer`)
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hrto_le : (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
      rw [← hes_split]; exact (hrto' (by rw [hcw_st]; trivial)).1
    have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) (UInt32.ofNat c'.send.una.val) =
          some (t0, r0) →
        r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
      intro _ hlt t0 r0 hls
      have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c'.send.una.val) = true := by
        unfold outstanding
        rw [hss0.2.1, hss0.2.2.1, huna_eq]
        rw [huna_eq, g_max] at hlt
        exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
          inRange32_of_lt_of_le hadv hlt env.flight_le⟩
      exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
    have htimer_disj : c'.timers.retransmit = seq.FAR ∨
        (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
          c'.timers.retransmit.val ∨
        c'.send.una = c'.send.max := by
      have hrt_eq : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
      have hrtt_eq : c'.rtt = c2.rtt := htk.rtt
      rcases r_rt with h1 | h2 | hfull
      · exact Or.inl (hrt_eq.trans h1)
      · exact Or.inr (Or.inl (by rw [hrt_eq]; simpa [TcpLayerTopCloseSpec.connRtoU64, hrtt_eq] using h2))
      · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready hes2_react
      hes2_nortt htime hrto_le hlastRto htimer_disj
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_bare_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hroom hseg hrst hsyn
    hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun htk hnow' hedge' (by omega)
    (by rw [hcw_st]; intro h; cases h) (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  -- The zero-window probe answer (RFC 9293 section 3.8.6.1): from the old row's probe record
  -- (`RowReads.probe_sync`), the ACK stage's answer and the new row's window read against the
  -- log with the receive appended (`proc_zwp`); the receive tail keeps the answer and the window.
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft
      (fun h => by
        obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; omega) (by have : c.recv.next.val < c.recv.edge.val := hroom; rw [hnext']; omega)
      hedge'
  have hrecv' := peerFin_bare_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom hseg
    hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready hirs' hedge' hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && ecnOn c) []
  -- `ecn_sync` (S3): read from the run, in and outside a SACK entry into recovery.
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
      (hrto' (by rw [hcw_st]; trivial)).1
    rw [procInc_entries] at hrto0
    have hlo : c.send.una.val - c.send.max_window.val ≤ ack.val := by omega
    obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
      open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hack_le⟩ hgo
    have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
    have hc2tw : c2.state ≠ .TimeWait := by rw [hc2est]; intro h0; cases h0
    have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hcex : x.d.ceHonored =
        ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
      (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
        (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
        (fun hc hecn =>
          TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
    by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · obtain ⟨hoc, hoe, hor⟩ := hpinE hent
      have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
          TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
          (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩ ::
            TcpLayerTopDataProcBurst.optCwnd
              (pinEntryRed c c2 sg) x.t) := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hoc, hoe, hor]
        exact burstEs_exit_eq _ _ _ _ _
      rw [hes_eq] at hrto0
      rw [hes_eq]
      exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        env hmatch0 (Or.inl hest) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (Or.inl hiu) rfl hcex rfl hlift hadv huna_rx hrb.ecn_off_quiet
        hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL hF)
    · obtain ⟨hoc, hoe, hor⟩ := hpin hent
      have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
          [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩] ++
          TcpLayerTopDataProcBurst.optCwnd
            (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hoc, hoe, hor, burstEs_some_eq]
      rw [hes_eq] at hrto0
      rw [hes_eq]
      exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        env hmatch0 (Or.inl hest) hseg hsyn hgo (fun _ => hc2tw)
        htk.agreed htk.send htk.rtt
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (Or.inl hiu) rfl hcex rfl hlift hadv huna_rx hrb.ecn_off_quiet
        hrb.ecn_may_mark hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env offers)
    (fun _ h => by cases h)
    (fun _ _ uOff hu _ _ => by rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto _ hurg] at hu; cases hu)
    hreact hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' (by rw [hunack']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun hntw => Or.inl (hntw_t hntw).2.1) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    htw_kao' (fun htw => absurd htw hntw') (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun hiu' hact => hsingle0 htk.cc hiu' hact _ _ _)
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hest]; trivial)).2 hui with s | s | s | s <;>
        rw [hest] at s <;> cases s)
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hearly_rows]; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  refine ⟨?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' (by rw [hrep']) (peerFin_ring_of_eq hRows hslot hopen
      (hbuf_k.trans (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg _ _ hgo).1)
      hedge' (by omega))
    hearly_cap hearly_runs hirs' hedge' (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨(hntw_t hntw').2.2.2.1, (hntw_t hntw').2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

section AdvCongAny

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

/-! ### `Fld.cong_sync` on an advancing peer-`<FIN>` ACK, in every open-data state -/

/-- **A trailing `cwndReduced` keeps `Fld.cong_sync`** (the ECN-Echo cut, RFC 3168 section
6.1.2, which the burst of an advancing ACK appends after its congestion record): the entry is no
congestion record, restart, loss, timeout, send or receive, so the congestion state in force,
the duplicate-ACK count, fast recovery, the loss episode and its rounds, the post-RTO recovery
point, the received segments and the congestion history all read the same before and after it,
and `established` ignores the protocol event it adds. -/
theorem cong_sync_snoc_cwndReduced {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)} {t : Nat}
    (h : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l nm row (procInc inc es)) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' row
      (procInc inc (es ++ [Entry.wire (.cwndReduced t)])) := by
  dsimp only [Fld.holds] at h ⊢
  set tr := entries inc.log ++ es with htr
  have hlog : entries (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).log =
      tr ++ [Entry.wire (.cwndReduced t)] := by
    rw [procInc_entries, htr, List.append_assoc]
  have hlog0 : entries (procInc inc es).log = tr := procInc_entries _ _
  have hproto : (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).proto =
      (procInc inc es).proto ++ [.cwndReduced t] := by
    show proj (entries _) = proj (entries _) ++ _
    rw [hlog, hlog0, TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_cwndReduced]
  have hag : (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).agreed = inc.agreed := rfl
  have hag0 : (procInc inc es).agreed = inc.agreed := rfl
  intro hft hest
  have hest0 : established inc.agreed (procInc inc es).proto = true := by
    rw [hproto, hag, TcpLayerTopCloseArriveClosingGoTiming.established_snoc_other _ _ _
      (fun _ h => by cases h) (fun _ h => by cases h)] at hest
    exact hest
  have old := h hft (by rw [hag0]; exact hest0)
  rw [hlog0, hag0] at old
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := old
  have hnosend : ∀ e ∈ ([Entry.wire (.cwndReduced t)] : List (Entry Msg)), ∀ s n, e ≠ .sent s n := by
    intro e he s n hs
    rw [List.mem_singleton] at he
    subst he
    cases hs
  have hcN : congestionNow (tr ++ [Entry.wire (.cwndReduced t)]) = congestionNow tr :=
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  have hdup : dupAcks inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = dupAcks inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction _ _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))
  have hinR : inRecovery inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = inRecovery inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction _ _ _ (Or.inr (Or.inr ⟨t, rfl⟩))
  have hlE : lossEpisode inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = lossEpisode inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction _ _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))
  have hrto : rtoRecoveryPoint inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) =
      rtoRecoveryPoint inc.agreed tr :=
    TcpLayerTopDataGeneralGoSameAckCong.rtoRecoveryPoint_snoc_congCwnd _ _ _ (Or.inr (Or.inl ⟨t, rfl⟩))
  have hrxs : rxs ((procInc inc es).proto ++ [.cwndReduced t]) = rxs (procInc inc es).proto := by
    rw [TcpLayerTopDataRfcRx.rxs_append]; simp [rxs, Event.rx?]
  rw [hlog, hag, hproto, hcN, hdup, hinR, hlE, hrto, hrxs]
  refine ⟨o1, o2, o3, o4, o5, o6, o7, fun ep hep => ?_, o9, o10, o11, ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
    exact ⟨e1, e2, e3, e4, e5, fun hpos => ⟨(e6 hpos).1, (e6 hpos).2.append hnosend⟩,
      e7.append hnosend (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
  · obtain ⟨prev, avoid, rep⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hlog, hag, hlE]
      rw [hlog0, hag0] at prev
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hlog, hag]
      rw [hlog0, hag0] at avoid
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc
      have hi' : i < tr.length := by
        by_contra hn
        rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
        exact hnosend _ (List.mem_of_getElem? hget) s n rfl
      rw [List.getElem?_append_left hi'] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      have hlen : (tr ++ [Entry.wire (.cwndReduced t)]).length = tr.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      rw [hlen]
      refine TcpLayerTopDataGeneralGoSameAckCong.avoid_step hy2 (Or.inl rfl) ?_ ?_
        (avoid i s n hi' hget hss y hy1 hy2 hocc)
      · refine TcpLayerTopDataGeneralGoSameAckCong.sum_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · obtain rfl : k = tr.length := by omega
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact TcpLayerTopDataGeneralGoSameAckCong.foldl_max_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · refine rowRepairHistory_append (inc := procInc inc es) [Entry.wire (.cwndReduced t)] rep
        (by rw [hlog, hlog0]) rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _)
        (Nat.le_refl _) id (fun j x m hj => ?_) (fun j t' cv pc hj => ?_)
      · rcases j with _ | j <;> simp at hj
      · rcases j with _ | j <;> simp at hj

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
    {samp : Option UInt32}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) :
    let x := openRx c c.now.val bts arv .process ceHon [] samp
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt none ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (burstEs t optRtt none (exitCong c2) false ++
          entryReaction c' t reduced)))) := by
  intro x
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnsr : c.state ≠ .SynReceived := (open_data_state_ne hopen).2.2.2.1
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hopen).2.1
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (outside (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside hrange
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htk.send, una2']
  have hmx : c'.send.max = c.send.max := by rw [htk.send, max2]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htk.send, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (open_data_state6 hopen)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 := go_snd_sync_open (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hft
    hntw (Or.inl hiu) hshift hseg hsyn hack rfl rfl hgo htk.send hft' hc'im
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
  have hwin : c'.has_rx_ack_window = true := by rw [htk.has_rx_ack_window, has2]
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [htk.last_rx_ack_window, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  have hfl_lt : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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
      · have pa := PartialAck.view_right (part hp) htk.congestion htk.send_cold
        have k := pa.2.2.2.2.2.2.1
        refine adv_cong_sync_partial hmatch0 hft hestL rfl hack hnew hF pa
          (by rw [htk.send_cold]; exact round hp) (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hmx (by rw [htk.agreed, agr2])
          (by rw [htk.ends, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_partial hmatch0 hft hestL hF hnew (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hfl_lt k.2.2.2.2.1 k.2.2.2.2.2
      · have hgt : c.congestion.recover.val < ack.val := by omega
        have fa : FullAck c c' c'.send.una := by
          rw [hua]; exact FullAck.view_right (full hgt) htk.congestion htk.send_cold
        refine adv_cong_sync_full hmatch0 hft hestL rfl hack hnew hF fa (by rw [hua]; exact hgt)
          huna'' (by rw [hua]; exact hrange.2) hmx (by rw [htk.agreed, agr2])
          (by rw [htk.ends, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_full hmatch0 hft hestL hF (hsaved hF) hnew env.snd_nxt fa
          (by rw [hua]; exact hgt) (by rw [hua]; exact hrange.2) huna'' env.flight_le
    · have hquiet : c2.congestion.recovery ≠ .Fast := fun hF2 => hno_ent ⟨hF2, fun h => hF h.1⟩
      by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
      · obtain ⟨ce_cg, frame, -, round, hc2, hk2⟩ := adv_ece_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF hece_on.1 (by rw [← hseg.flags]; exact hece_on.2)
          hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htk.send_cold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        have hcg' : c'.congestion = { ce_cg with duplicate_acks := 0#u64, recovery := .None } :=
          htk.congestion.trans hc2
        have hprevL := adv_prev_loss_proc (l := l) (nm := slotRecordId at_ c) (m := m) (t := t)
          (optRtt := optRtt) (optUrg := none)
          (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hua]; exact hadv)
          (by rw [hua]; exact hrange.2) (by rw [hua]; exact huna') hfl_lt hk'
        exact adv_cong_sync_quiet hmatch0 hft hestL rfl hack hnew hF
          (by rw [hcg']; exact frame.1) (by rw [hcg']) (by rw [hcg']; exact frame.2.1)
          (by rw [htk.congestion]; exact hquiet) (by rw [hcg']; exact frame.2.2.2.2.2.1)
          (Or.inr (by rw [hcg']; exact frame.2.2.2.2.1)) (by rw [hcg']; exact round)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2]) hprevL hwin hlastw hfl_lt
          hntw
      · have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
          cases he : c.agreed.ecn with
          | Off => exact Or.inl rfl
          | On =>
            cases hf : x.seg.header.flags.ece with
            | false => exact Or.inr rfl
            | true => exact absurd ⟨he, hf⟩ hece_on
        obtain ⟨bytes', cg, hcg, hc2, hk2, -, _⟩ := adv_open_congestion_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong.1
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htk.send_cold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        exact adv_cong_sync_open_cc hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
          (by rw [htk.congestion, hc2]; exact cc_ack_of hcg) (by rw [htk.congestion]; exact hquiet)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2]) hk' hwin hlastw hfl_lt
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
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' x'
          (procInc inc (Entry.received x m :: (headEs t optRtt none ++
            [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
              x'.congestion.mss.val⟩]))) →
        bE.congestion.recovery = .None → bE.congestion.duplicate_acks = 0#u64 →
        c2.congestion.mss = bE.congestion.mss →
        c2.congestion.round_end = bE.congestion.round_end →
        c2.send_cold.prev_loss_start = bE.send_cold.prev_loss_start →
        c2.send_cold.prev_loss_end = bE.send_cold.prev_loss_end →
        c2.recovery_exit = some ⟨bE.congestion.cwnd, bE.congestion.ssthresh, bE.congestion.mss⟩ →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
          (procInc inc (Entry.received x m :: (burstEs t optRtt none (exitCong c2) false ++
            entryReaction c' t reduced))) := by
      intro bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre hrecX hdupX e1 e3 e9 e10 eX
      set hs1 : List (Entry Msg) := headEs t optRtt none ++
        [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩] with hs1d
      have hex : exitCong c2 = some ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩ := by
        unfold exitCong; rw [eX, hxc]; rfl
      have hlog : procInc inc (Entry.received x m :: (burstEs t optRtt none (exitCong c2) false ++
            entryReaction c' t reduced)) =
          procInc (procInc inc (Entry.received x m :: hs1)) (entryReaction c' t reduced) := by
        rw [hex, hs1d]
        simp [TcpLayerTopDataGeneralGoLog.procInc, burstEs, headEs, TcpLayerTopDataProcBurst.optEntry,
          TcpLayerTopDataProcBurst.optCwnd]
      rw [hlog]
      have hneu1 : ∀ e ∈ hs1, TcpLayerTopDataGeneralGoAdvCong.Neutral e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact (headEs_quiet3 t optRtt none e he).1.neutral
        · rw [List.mem_singleton] at he
          exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from Or.inr (Or.inr ⟨_, _, he⟩)).neutral
      have hprojH1 : proj hs1 = [] := by
        unfold proj
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        rcases List.mem_append.mp he with he | he
        · rcases (headEs_quiet3 t optRtt none e he).1 with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ |
            ⟨t, c, rfl⟩ <;> rfl
        · rw [List.mem_singleton] at he; subst he; rfl
      have hpro : (procInc inc (Entry.received x m :: hs1)).proto = inc.proto ++ [.received x] := by
        rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojH1, List.append_nil]
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hxmax : x'.send.max = c.send.max := by rw [hxs, hmx]
      refine TcpLayerTopDataGeneralGoAdvCongCc.entry_cong_sync_step hpre (by rw [hxst]; exact hft')
        ?_ (by rw [hxc]; exact hrecX) (by rw [hxc]; exact hdupX) ?_ ?_ ?_ ?_ ?_ ?_
        (by rw [hxs]) (by rw [hxs]) (by rw [hxa]) (by rw [hxe]) ?_ ?_ (by rw [htk.congestion]; exact r0) ?_ ?_ ?_ ?_ ?_ ?_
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
      · rw [htk.congestion, hxc]; exact e1
      · rw [htk.congestion]; exact r2
      · rw [htk.congestion, r4, hxmax]
      · rw [htk.congestion, hxc]; exact e3
      · rw [htk.send_cold, r7, hxmax, hxuna]
      · rw [htk.send_cold]; exact r8
      · rw [htk.send_cold, hxk]; exact e9
      · rw [htk.send_cold, hxk]; exact e10
      · have hb := TcpLayerTopDataArriveQuietResidual.adv_entry_budget (rest := hs1) (m := m) (bufLaw laws)
          (runsLaw laws) env hmatch0 hrec.1.flight_cover hft hnsr hntw hiu hgo hlift hadv hsaved
          huna' hprojH1 htk.send_cold hent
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
          hadv tail hent.1 branch xfin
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
        (t := t) (optRtt := optRtt) (optUrg := none) hmatch0 hft hestL rfl hack hnew hF hfa
        (by rw [hxuna]; exact hgt) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htk.agreed, agr2]) (by rw [hxe, htk.ends, ends2])
        (TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_finish (m := m)
          (rs := headEs t optRtt none ++ [Entry.congestion t ⟨x'.congestion.cwnd.val,
            x'.congestion.ssthresh.val, x'.congestion.mss.val⟩]) hep g1 g2 (hsaved hF) g3
          (by rw [hxuna]; exact hgt) hnew env.snd_nxt (by rw [hxuna]; exact hrange.2)
          (by rw [hxuna]; exact huna') env.flight_le (by rw [hxk, hxuna]; exact f8)
          (by rw [hxk, hxuna]; exact f9)
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact (headEs_quiet3 t optRtt none e he).1.neutral
            · rw [List.mem_singleton] at he
              exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from
                Or.inr (Or.inr ⟨_, _, he⟩)).neutral)
          (by rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp) rfl)
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre f1 f4 e1 e3 e9 e10 (eX rfl)
    by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
    · -- ECN-Echo: the cut values, then the entry
      obtain ⟨ce, bE, d, frame, -, round, xcong, xcold, xuna, xmax, -, -, tail, branch, -, xfin⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF hece_on.1
          (by rw [← hseg.flags]; exact hece_on.2)
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core
          (by rw [xcong]; show ce.mss.val ≤ 65535; rw [frame.1]; exact env.cong.1)
          (by rw [xcong]) (by rw [xcong]) xuna xmax hadv tail hent.1 branch xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hprevL := TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_proc (l := l)
        (nm := slotRecordId at_ c) (m := m) (t := t) (optRtt := optRtt) (optUrg := none)
        (cv := ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val, x'.congestion.mss.val⟩)
        hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hxuna]; exact hadv)
        (by rw [hxuna]; exact hrange.2) (by rw [hxuna]; exact huna') hfl_lt hk'
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_quiet (l' := l') (nm' := nm') (m := m)
        hmatch0 hft hestL rfl hack hnew hF
        (by rw [hxc, xcong]; exact frame.1) (by rw [hxc, xcong]) (by rw [hxc, xcong]; exact frame.2.1)
        (by rw [hxc, xcong]; intro h; cases h) (by rw [hxc, xcong]; exact frame.2.2.2.2.2.1)
        (Or.inr (by rw [hxc, xcong]; exact frame.2.2.2.2.1)) (by rw [hxc, xcong]; exact round)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htk.agreed, agr2]) (by rw [hxe, htk.ends, ends2]) hprevL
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
      obtain ⟨_, cg, bE, d, step, xcong, xcold, -, xuna, xmax, -, -, tail, branch, -, -, -, -, xfin⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong.1
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold
      have shape : cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 ∧ cg.mss = c.congestion.mss := by
        rcases step with hopen | ⟨-, hshape⟩
        · obtain ⟨heq, -, -, -⟩ := TcpLayerTopDataGeneralGoAdvCong.open_ack_step hopen
          refine ⟨by rw [heq], by rw [heq], by rw [heq]⟩
        · exact ⟨by rw [hshape.1], by rw [hshape.1], by rw [hshape.1]⟩
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [xcong, shape.2.2]; exact env.cong.1)
          (by rw [xcong]; exact shape.1) (by rw [xcong]; exact shape.2.1) xuna xmax hadv tail hent.1
          branch xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_open_cc (l' := l') (nm' := nm') (m := m)
        (t := t) (optRtt := optRtt) (optUrg := none)
        hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
        (by rw [hxc, xcong]; exact TcpLayerTopDataGeneralGoAdvCongCc.cc_ack_of step)
        (by rw [hxc, xcong, shape.1]; intro h; cases h)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htk.agreed, agr2]) (by rw [hxe, htk.ends, ends2]) hk'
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
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) :
    let x := openRx c c.now.val bts arv .process ceHon [] samp
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t optRtt none (pinCong c c2 c' ack)
        (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  have hany := peerFin_est_bare_adv_cong_sync_any (l' := l') (nm' := nm') (m := m)
    (t := c.now.val) (optRtt := optRtt) (reduced := pinEntryRed c c2 sg) (bts := bts)
    (ceHon := ceHon) (samp := samp)
    hR hcs_nm hmatch0 hrec env hopen hiu hseg hsyn hack hgo hlift hadv htk hft'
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

/-- **`Fld.cong_sync` on a bare peer `<FIN>` at an ACK that does not advance**, in any open-data
state past our SYN (`hiu`), for any receive tail that keeps the ACK check's send and congestion
state (`FinTailKeep c2 c'`), for the record's new log with the pinned reaction (`pinReaction`):
when the ACK check takes the SACK entry (`advEntered`, so the recovery state changed and
SEG.ACK = SND.UNA: `peerFin_nonAdv_entered`) the entry's loss suffix (`same_ack_entry_cong_sync`:
a `<FIN>` is no duplicate either side counts); otherwise the quiet reaction with the recovery
state kept (`peerFin_est_bare_same_ack_cong_sync`). -/
theorem peerFin_est_bare_nonAdv_cong_sync
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {ceHon : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hnadv : ¬ c.send.una.val < ack.val) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t none none none false ++
        pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  obtain ⟨hE, hNE⟩ := peerFin_nonAdv_entered env hrec.2.1.fast_una_le hfin_u8 hgo hlift hle
  have hb : burstEs x.t none none none false = [] := rfl
  rw [hb, List.nil_append]
  by_cases hadv : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- The SACK entry: its loss suffix.
    obtain ⟨hentered, hua⟩ := hE hadv
    obtain ⟨una2, max2, ends2, agr2, has2, last2⟩ :=
      peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env hgo hlift hle
    have huna : c'.send.una = c.send.una := by rw [htk.send, una2]
    rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hadv).2.2]
    have hrl : TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) =
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (pinEntryRed c c2 sg) := by
      unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataGeneralGoReact.lossSuffix
      rw [huna, TcpLayerTopDataProcBurst.optEntry_some]
      rfl
    rw [hrl]
    have hak : x.seg.header.ack = UInt32.ofNat c.send.una.val := by
      have hge : 4294967296 ≤ c.send.una.val := by
        rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
        exact Nat.le_trans env.iss_lo env.iss_le_una
      have hlt : c.send.una.val < 2 ^ 62 := by
        rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
        exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt)
      have hsame : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans hlift)
      rw [hsame, hua] at value
      have hb : sg.ack.val < 4294967296 := peerFin_u32_val_lt sg.ack
      change arv.segment.header.ack = _
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
      exact (TcpLayerAcceptable.at_next _ _ hge hb).mp value.symm
    have hnodup : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
      intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
    exact TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
      (ur := []) env hmatch0 hrec.1 hiu hgo hseg rfl hack hak
      (fun h => hnodup ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (iff_of_false (by rw [peerFin_isDuplicateAck_false inc.agreed inc.proto x hfin]; decide)
        hnodup) hentered huna
      (by rw [htk.send, max2]) (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2])
      htk.congestion htk.send_cold (by rw [htk.has_rx_ack_window, has2])
      (by
        rw [htk.last_rx_ack_window, last2]
        change sg.window.val = arv.segment.header.window.toNat
        rw [hseg.window, UInt16.toNat_ofNat']
        have hb : sg.window.val < 65536 := sg.window.hBounds
        exact (Nat.mod_eq_of_lt hb).symm)
      (Or.inl rfl)
  · -- No SACK entry: the quiet reaction, the recovery state kept.
    have hq : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
      unfold pinReaction; rw [ite_eq_right hadv, ite_eq_right hnadv]
    rw [hq]
    exact peerFin_est_bare_same_ack_cong_sync hmatch0 env hiu hseg hack hfin hgo htk hlift hle
      (hNE hadv) _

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
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hft' : HasFourTuple c'.state) :
    let x := openRx c c.now.val bts arv .process ceHon [] (sampOf c sg.stamps ack tv)
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t (rttOf c sg.stamps ack tv) none
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  by_cases hadv : c.send.una.val < ack.val
  · exact peerFin_adv_cong_sync_pinned (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hR hcs_nm hmatch0 hrec env hopen hiu hseg hsyn hack hgo hlift hadv htk hft'
  · have hsn : sampOf c sg.stamps ack tv = none := by simp [sampOf, hadv]
    have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
    obtain ⟨hpc, hpr⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
    show Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon []
        (sampOf c sg.stamps ack tv)) m :: (burstEs c.now.val (rttOf c sg.stamps ack tv) none
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val)))
    rw [hsn, hrn, hpc, hpr]
    exact peerFin_est_bare_nonAdv_cong_sync (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hmatch0 hrec env hiu hseg hack hfin hgo htk hlift hadv

#print axioms cong_sync_snoc_cwndReduced
#print axioms peerFin_est_bare_adv_cong_sync_any
#print axioms peerFin_adv_cong_sync_pinned
#print axioms peerFin_cong_sync_pinned

/-- **`ReactionStep` of an advancing ACK on a bare peer `<FIN>` in any open-data state**
(RFC 6675 section 5, RFC 5681 section 3.2): with no SACK entry the reaction list is empty
(`pin_facts`, `reactionStep_nil`); when the ACK check enters SACK recovery (`advEntered`), the
burst carries the pre-entry record and the reaction is the entry's loss reaction
(`adv_sack_entry_step`), SND.UNA after the arrival from `go_snd_sync_open`, the tail keeping the
ACK check's send and congestion state (`FinTailKeep`). -/
theorem peerFin_est_bare_adv_reaction_step
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ds : fictionet_proto_tcp.segment.Summary}
    {ack : U64} {optRtt : Option Nat} {ceHon : Bool} {samp : Option UInt32}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hle : ack.val ≤ c.send.max.val)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sackLen = ds.sack_len) ∨
      (sackLen = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hfin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val)
    (hsmssCap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process ceHon [] samp) m])) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process ceHon [] samp) m ::
        burstEs c.now.val optRtt none (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) := by
  by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  swap
  · rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.1 hadv hE).2.1, ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack)
      (sg := sg) (t := c.now.val)).2.1 hadv hE).2.2]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
  obtain ⟨hcg, hcr, hpr⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.2.1 hE
  rw [hcg hadv, hcr, hpr]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hopen).2.1
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  have hgo' := hgo
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -⟩ := inside ⟨by omega, hle⟩
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htk.send, una2']
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htk.send, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (open_data_state6 hopen)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 := go_snd_sync_open (m := m) (x := openRx c c.now.val bts arv .process ceHon [] samp)
    (bufLaw laws) (runsLaw laws) env hmatch0 hft hntw (Or.inl hiu) hshift hseg hsyn hack rfl rfl
    hgo' htk.send hft' hc'im
  have huna' : (sndState inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] samp)])).una =
      UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc _ m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hua] at h1
    exact h1
  exact TcpLayerTopDataGeneralGoAdvSackStep.adv_sack_entry_step config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (x := openRx c c.now.val bts arv .process ceHon [] samp) (m := m)
    (t := c.now.val) (optRtt := optRtt) (optUrg := none) (reduced := pinEntryRed c c2 sg)
    env hmatch0 hiu hgo' rfl hack hlift hadv hle
    (TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL) hE
    hrec.2.2.2 hrep hsackArg huna' hfin hua htk.congestion htime (Nat.le_refl _) hsmssCap

#print axioms peerFin_est_bare_adv_reaction_step

/-! ### The RTO estimate after a general peer-`<FIN>` receive (`other_fin`) -/

/-- **SYN acknowledgment after a processed ACK** (`sndStep`): our SYN counts as acknowledged
after the segment exactly when it did before, or SND.UNA was ISS and the segment acknowledges
something new. -/
theorem synAcked_snoc_rx_acksNew (a : Agreed) (p : List Event) (x : Rx)
    (hproc : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true) :
    (sndState a (p ++ [.received x])).synAcked =
      ((sndState a p).synAcked ||
        ((sndState a p).iss == some (sndState a p).una && acksNew a p x)) := by
  have e := (TcpLayerTopDataGeneralGoAckObs.observers_after a p x [] (fun _ h => by cases h)).1
  rw [List.append_nil] at e
  unfold acksNew
  rw [e]
  unfold sndStep
  dsimp only
  have hc : (x.d.action == .process && x.seg.header.flags.ack &&
      (sndState a p).iss.isSome) = true := by simp [hproc, hack, hiss]
  simp only [hc, ↓reduceIte]
  by_cases hadv : (lt32 (sndState a p).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState a p).nxt) = true
  · simp only [hadv, ↓reduceIte]
    rw [Bool.and_eq_true] at hadv
    rw [hadv.1]
  · rw [Bool.not_eq_true] at hadv
    simp only [hadv, Bool.false_eq_true, ↓reduceIte, TcpLayerTopDataGeneralGo.not_lt32_of_eq rfl]

/-- **An entry that is no RTT sample, clearing or timeout keeps the RTO state** when it leaves
`established` as it was: the only other change of `rtoStep` is the re-initialisation of RFC 6298
section 5 rule (5.7), at the entry that establishes the connection. -/
theorem rtoAfter_snoc_est_eq {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (h : established a (proj (tr ++ [e])) = established a (proj tr)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [h]
  generalize established a (proj tr) = b
  cases b <;> cases e <;> simp at hkind ⊢

/-- **Reaction entries without an RTT sample keep the RTO state**, established or not: they
add only `cwndReduced` protocol events, which leave `established` as it was. -/
theorem rtoAfter_append_reactions (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  have hestEq : ∀ (tr' es' : List (Entry Msg)), (∀ e ∈ es', ReactEntry e) →
      established a (proj (tr' ++ es')) = established a (proj tr') := by
    intro tr' es' hes'
    rw [TcpProtoSpec.SendStream.proj_append]
    unfold established peerSyn
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes'),
      TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ (cwndOnly_proj hes')]
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre, ReactEntry y := fun y hy => hes y (List.mem_append_left _ hy)
    have hpre' : ∀ y ∈ pre, y.isRtt = false := fun y hy => hno y (List.mem_append_left _ hy)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have he' := hno e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, rtoAfter_snoc_est_eq p a _ e (by
        rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
        · cases he'
        all_goals trivial)
      (hestEq _ [e] (fun y hy => by rw [List.mem_singleton] at hy; rw [hy]; exact he)),
      ih hpre hpre']

/-- **`RtoEst` of the row after a general peer-`<FIN>` receive** in ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 (text with the FIN, or a FIN held beyond RCV.NXT), for a receive tail that keeps the
ACK check's RTT state (`TailKeep c2 c'`), the RTT sample the run's (`rttOf`), any urgent report,
congestion record and window cut, and reactions at the arrival's time without a sample:
- an advancing ACK past our SYN: the ACK check's sample (`peerFin_est_adv_ack_stage`,
  `advancing_ack_rto_sync`);
- the ACK of our SYN (FIN-WAIT-1 at SND.UNA = ISS): the handshake's RTT state ended, then the
  sample (`arrive_ack_with_syn_observation_spec`, `establishing_ack_rto_sync`);
- an ACK of nothing new: the ACK check and the tail keep the estimator
  (`peerFin_nonAdv_c2_kept`), and the receive and its reactions keep the RTO state of the log,
  established or not (`synAcked_snoc_rx_acksNew`, `rtoAfter_snoc_est_eq`,
  `rtoAfter_append_reactions`). -/
theorem peerFin_other_rtoEst {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
    {optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hhi : ack.val ≤ c.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (htk : TcpLayerTopRowRecovery.TailKeep c2 c')
    (hrs : ∀ e ∈ rs, (Reaction e ∧ e.time = c.now.val) ∧ e.isRtt = false) :
    let x := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m ::
      (burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs))) := by
  intro x
  have hopen : IsOpenDataState c.state := by
    rcases hst3 with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (open_data_state6 hopen)
      (by rw [hcs_nm]; simp) hmatch0
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnewEq : acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack.val) :=
    peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift _ _ _
  have hsaEq := synAcked_snoc_rx_acksNew inc.agreed inc.proto x rfl hack hiss_some
  have hpsEq := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1
  have hestEq : established inc.agreed (inc.proto ++ [.received x]) =
      ((sndState inc.agreed inc.proto).synAcked ||
        ((sndState inc.agreed inc.proto).iss == some (sndState inc.agreed inc.proto).una &&
          acksNew inc.agreed inc.proto x)) := by
    unfold established; rw [hpsEq, env.peer_syn, hsaEq]; rfl
  have hestL_eq : established inc.agreed inc.proto = (sndState inc.agreed inc.proto).synAcked := by
    unfold established; rw [env.peer_syn]; rfl
  have hrsR : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he => (hrs e he).1
  have hrsN : ∀ e ∈ rs, e.isRtt = false := fun e he => (hrs e he).2
  let es2 : List (Entry Msg) := burstEs x.t none optUrg optCong emitCwndRed ++ rs
  have hes_split : burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs =
      TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt x.t) ++ es2 := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
  have hes2R : ∀ e ∈ es2, ReactEntry e := burstEs_react hrsR
  have hes2N : ∀ e ∈ es2, e.isRtt = false := burstEs_nortt hrsN
  by_cases hadv : c.send.una.val < ack.val
  · by_cases hui : c.send.una = c.send.iss
    · -- the ACK of our SYN: the old log is not established, the arrival establishes it
      have hnest : established inc.agreed inc.proto = false := by
        rw [hestL_eq, hss0.2.2.2.1, hui]; simp
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hestEq, hss0.2.2.2.1, hss0.1, hss0.2.1, hnewEq, decide_eq_true hadv, hui]; simp
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      obtain ⟨_step2, c2', hrun2, syn⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift ⟨hlo, hhi⟩ env.state env.cold
          env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight'
      rw [hgo] at hrun2
      obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
      obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
      have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := htk.rtt
      rw [← hc2, ← e_rtt] at obs
      have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
      have hnative : rttOf c sg.stamps ack tv =
          (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
            fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
        exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
      rw [hes_split]
      exact fun _ => (TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
        (l' := []) (nm' := 0) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hnest hestAfter hes2R hes2N began cfg obs htvx hnative
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft)).2
    · -- an advancing ACK past our SYN: the ACK check's sample
      have hiu : c.send.iss.val < c.send.una.val := by
        have := env.iss_le_una
        have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
        omega
      have hnacked : (match c.send.fin with
          | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
          | _ => false) = false ∨ c.state = .FinWait1 := by
        rcases hst3 with hE | hF1 | hF2
        · left; rw [hRows.est_fin_none at_ c hslot hE]
        · exact Or.inr hF1
        · exfalso
          obtain ⟨hum, -⟩ :=
            TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hF2
          rw [hum] at hadv; omega
      obtain ⟨-, -, -, -, -, -, hobs⟩ := peerFin_est_adv_ack_stage env hnacked hlift hadv hhi hgo
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      have hestL : established inc.agreed inc.proto = true := by
        rw [hestL_eq, hss0.2.2.2.1]; exact decide_eq_true hiu
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hestEq, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      rw [hes_split]
      exact fun _ => (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := []) (nm' := 0) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2R hes2N observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft)).2
  · -- an ACK of nothing new: no sample, the estimator and the RTO state kept
    have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
    have hrtt : c'.rtt = c.rtt :=
      htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
        (Or.inl hfin) hgo hlift hadv).1
    have hnew_f : acksNew inc.agreed inc.proto x = false := by
      rw [hnewEq]; exact decide_eq_false hadv
    have hestRx : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
        established inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]
      show established inc.agreed (inc.proto ++ [.received x]) = established inc.agreed inc.proto
      rw [hestEq, hestL_eq, hnew_f]; simp
    have hesR : ∀ e ∈ burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs,
        ReactEntry e := burstEs_react hrsR
    have hesN : ∀ e ∈ burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs,
        e.isRtt = false := by
      rw [hrn]; exact burstEs_nortt hrsN
    intro _
    show RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries (procInc inc (Entry.received x m ::
        (burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs))).log)).estimate
    rw [procInc_entries, show ∀ (A : List (Entry Msg)) (b : Entry Msg) (B : List (Entry Msg)),
        A ++ b :: B = (A ++ [b]) ++ B from fun _ _ _ => by simp,
      rtoAfter_append_reactions _ _ _ _ hesR hesN,
      rtoAfter_snoc_est_eq _ _ _ _ trivial hestRx, hrtt]
    exact hrec.1.rto_est_sync hft

#print axioms synAcked_snoc_rx_acksNew
#print axioms rtoAfter_snoc_est_eq
#print axioms rtoAfter_append_reactions
#print axioms peerFin_other_rtoEst

/-- **Discharged `Established → CloseWait` non-advancing bare in-order `<FIN>` `ProcRowOk`**
(covers BOTH `est_bare_same_ack` where `ack = c.send.una` AND `est_bare_old_ack` where
`ack.val < c.send.una.val`): discharges `AdvReactionOk` (on `optCong = none`), ALL 34 outer
`ProcRowOk` fields, and **55/59 `RowMatchesInc` fields** (`rto_sync`, `last_send_rto`, `karn_sync`,
`urgent_sync`, `alive_sync` from `hpr_off` + `hzwp`, `owed_sync` from the owed ACK's serial
window, `ts_sync`, all 5 receive fields, `snd_sync`, `state_sync`, `no_pending_obl`, and
`retrans_sync` and `retrans_timer_ge_lastSend` from the same-ACK walk), leaving only `cong_sync`,
`ecn_sync`, and `ReactionStep` (`hzwp` from `proc_zwp`). -/
theorem peerFin_est_bare_nonAdv_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established) (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs := pinReaction c c2 c' ack sg c.now.val
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs) :
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let es : List (Entry Msg) := burstEs x.t none none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t none none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m none none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hstep := hleaf
  -- the witnesses: no congestion record in the burst; after it the SACK entry's loss reaction
  -- when the ACK check enters recovery, the same-ACK quiet reaction otherwise (`pinReaction`)
  let rs := pinReaction c c2 c' ack sg c.now.val
  have hrs_all : ∀ e ∈ rs, (Reaction e ∧ e.time = c.now.val) ∧ e.isRtt = false :=
    (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).1
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he => (hrs_all e he).1
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he => (hrs_all e he).2
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)
      m none none none false :=
    peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
  refine ⟨none, false, rs, hreact_full, hrs, hstep, ?_⟩
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
  let es := burstEs x.t none none none false ++ rs
  let rest := advRest (slotRecordId at_ c) x.t none none none false rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', hrfin',
      hearly0, hrep', hgen, hends', _, _, hnow', _, _, hrq, _, _, _, _, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready
  obtain ⟨hcw_st, _, _, _, hst_sync, _, _⟩ :=
    peerFin_est_bare_state_sync hrel hR hRows hslot hcs_nm hmatch0 env hest hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack', htw_kao', hon_pr, hpa_eq⟩ :=
    peerFin_bare_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inl hest) hfresh
      hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
      none hready (fun h => by rw [hest] at h; cases h) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by rw [hfin_none] at hs; cases hs
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  have hcong' := peerFin_est_bare_nonAdv_cong_sync (l' := l ++ procEv (slotRecordId at_ c) inc.pair
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none) m ::
      advRest (slotRecordId at_ c) c.now.val none none none false (pinReaction c c2 c' ack sg c.now.val))
    (nm' := slotRecordId at_ c) (m := m) (bts := bts) (ceHon := arv.ce && ecnOn c)
    hmatch0 hrec env hiu hseg hack hfin hgo htk hlift hnadv
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := bts) hRows hslot hopen hmatch0
    env hseg hack (Or.inl hfin) hgo htk hlift hnadv hiss_max hestL hready hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_bare_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hroom hseg hrst hsyn
    hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun htk hnow' hedge' (by omega)
    (by rw [hcw_st]; intro h; cases h) (arv.ce && ecnOn c) [] none hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  -- The zero-window probe answer (RFC 9293 section 3.8.6.1): from the old row's probe record
  -- (`RowReads.probe_sync`), the ACK stage's answer and the new row's window read against the
  -- log with the receive appended (`proc_zwp`); the receive tail keeps the answer and the window.
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft
      (fun h => by
        obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; omega) (by have : c.recv.next.val < c.recv.edge.val := hroom; rw [hnext']; omega)
      hedge'
  have hrecv' := peerFin_bare_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom hseg
    hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun none hready hirs' hedge' hes
  -- `retrans_sync` and `retrans_timer_ge_lastSend` on an ACK of nothing new, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`): the shared same-ACK walk (`same_ack_retrans_walk`) and
  -- `same_ack_retrans_sync_row`; the stage's kept-or-armed retransmission timer past the last
  -- send plus its RTO. Our FIN is unsent, so the ACK stage keeps its row; the receive tail keeps
  -- the retransmission state, the send record, the outstanding time and the timer.
  obtain ⟨-, hout_since⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inl hest)
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
  obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
  rw [hack_eq0] at hlo0 hhi0
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨hlo0, hhi0⟩
  have k_una : c'.send.una = c.send.una := by
    obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -⟩ := hin2' hrange
    rw [htk.send, huna2]; simp [hnadv]
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨w_zero, w_nz⟩ :=
      TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inl hest) hgo hlift
        (Nat.le_of_not_lt hnadv)
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
    have hum' : c'.send.una.val ≤ c'.send.max.val := by rw [k_una, g_max]; exact env.una_le_max
    have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
    rw [hp1, ha1] at hss1
    have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
    have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c.send.una.val := by
      rw [hss1.2.1, k_una]
    have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
        decide (c'.send.window = 0#u64) := by
      have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
        hiu' hum'
      unfold zeroWindowRegime
      rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
      exact hadz
    exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
      (by rw [hest]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max hidle'
      (by simpa only [decide_eq_true hiu] using hsa1) huna1
      (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
      (fun _ hz => by
        rw [htk.retrans, hout_since]
        exact w_zero hiu (by rwa [htk.send] at hz))
      (fun h0 h1 => by
        rw [htk.retrans, hout_since]
        exact w_nz.1 h0 (by rwa [htk.send] at h1))
      (fun before => (Nat.not_le_of_lt hiu before).elim)
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
        env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hc2r : c2 = r := (r_after.1 (by simp [hfin_none])).2
    obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hnadv
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    have hlog : entries (procInc inc (.received x m :: es)).log =
        (entries inc.log ++ [Entry.received x m]) ++ es := by
      rw [procInc_entries]; simp
    have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
    rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
      TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (Entry.received x m) _ trivial
        (synRtoReinit_false_of_established _ hestL), k_una] at last
    rw [k_una] at houts
    have hk_max := congrArg UScalar.val g_max
    have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
        true :=
      TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
        c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
        (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
    have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
      hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
    have hrto_old := ((hmatch0.rto_sync hft).1)
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
    rcases hrt with kept | armed
    · have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0', hrto_old]
  -- `ecn_sync`: the same-ACK walk, in and outside a SACK entry (`peerFin_nonAdv_ecn_sync`)
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hes_eq : es = rs := by
      show burstEs x.t none none none false ++ rs = rs
      simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
    rw [hes_eq]
    obtain ⟨_, _, hrecv2, -⟩ :=
      open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift hrange hgo
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hcex : x.d.ceHonored =
        ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
      (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
        (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
        (fun hc hecn =>
          TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
    exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      env hmatch0 (Or.inl hest) hseg hsyn hfin hgo hlift hnadv g_agr k_una g_max hfin'
      (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
        (Or.inl hfin) hgo hlift hnadv).1)
      (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
        (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw))
      (fun _ => hrt_c2) (fun htw => absurd htw hntw') hiss_max hestL hready rfl hcex rfl
      (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
        hlift hnadv _ _ _)
      hrb.ecn_off_quiet hrb.ecn_may_mark
      g_iss (by rw [hcw_st]; intro h; cases h) hrec.2.1.fin_past_iss
      (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
      hrec.2.1.fast_una_le htk.congestion
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) none
    (fun _ h => by cases h) hrq
    (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env offers)
    (fun _ h => by cases h)
    (fun _ _ uOff hu _ _ => by rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto _ hurg] at hu; cases hu)
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' (by rw [hunack']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun hntw => Or.inl (hntw_t hntw).2.1) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    htw_kao' (fun htw => absurd htw hntw') (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => burst_single (Or.inl ⟨rfl, pinReaction_single⟩))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hest]; trivial)).2 hui with s | s | s | s <;>
        rw [hest] at s <;> cases s)
  obtain ⟨hearly_rows, _⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inl hest)
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hearly_rows]; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  refine ⟨?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' (by rw [hrep']) (peerFin_ring_of_eq hRows hslot hopen
      (hbuf_k.trans (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg _ _ hgo).1)
      hedge' (by omega))
    hearly_cap hearly_runs hirs' hedge' (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨(hntw_t hntw').2.2.2.1, (hntw_t hntw').2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

/-- **Discharged `CloseWait → CloseWait` duplicate `<FIN>` `ProcRowOk`** (`c.recv.fin = true`,
`rxVerd = .accept`): discharges ALL 34 outer `ProcRowOk` fields + **51/59 `RowMatchesInc` fields**
including **100% unconditional `owed_sync`** (not even `hnxt` needed!), `alive_sync` from
`hpr_off` + `hzwp`, `ts_sync`, all 5 receive fields, `snd_sync`, `state_sync`, and
`no_pending_obl` (and on non-advancing ACK, `peerFin_nonAdv_advReactionOk` +
`peerFin_nonAdv_rto_last_karn_urgent` also discharge `AdvReactionOk` on `optCong = none` +
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` → **55/59**!). -/
theorem peerFin_closeWait_dup_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs ∧
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc') :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hcw]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hreact_or, hstep, hcong'⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcong' hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcong' hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcong' hpin hpinE
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
  let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, hstep, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  obtain ⟨hcw_st, hrecv', hrep', hbuf_cw, hearly_eq, htk, hgen, _, _, _, hnow', _, _, hrq, _, _, _,
    howes_acc⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hchecks.1 hchecks.2 hgo hrun samp
  have hack_owed' : c'.ack_owed = true := howes_acc.1
  have howes' : c'.owes = true := howes_acc.2
  obtain ⟨hcms', hrt_c2, hrt_ack, _, htw_far, htwf_false, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos,
      hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm', hon_pr,
      hos_eq, hpa_eq⟩ :=
    peerFin_closeWait_dup_timers hRows hNB hslot hcs_nm hmatch0 env hcw hrfin hseg hrst hsyn hack
      hfin hchecks.1 hchecks.2 hgo hrun hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hcw_no_fin : activeClose inc.agreed inc.proto = false ∧ ourFinSeq inc.proto = none := by
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
    have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
    rw [hcw] at htw0 hcl0 hla0 hofa0
    have hna : activeClose inc.agreed inc.proto = false := by
      cases hac : activeClose inc.agreed inc.proto with
      | false => rfl
      | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
    have hof0 : ourFinSeq inc.proto = none := by
      cases h0 : ourFinSeq inc.proto with
      | none => rfl
      | some fs => unfold lastAck at hla0; simp [hna, h0, hpf1] at hla0
    exact ⟨hna, hof0⟩
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs => by
    have h3 := (hmatch0.fin_sent_iff hft).1 at' hs
    rw [hcw_no_fin.2] at h3; cases h3
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_closeWait_dup_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hRows hslot
      hcs_nm hmatch0 env hcw hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have hst_sync : StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state := by
    rw [hcw_st]
    have hof : ourFinSeq (inc.proto ++ [.received x]) = none := by
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1]
      exact hcw_no_fin.2
    have hna : activeClose inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open]; exact hcw_no_fin.1
    have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
      unfold ourFinAcked; rw [hof]
    exact ⟨by unfold timeWait; simp [hna], by unfold closing; simp [hna],
      by unfold lastAck; simp [hof], hofa⟩
  -- The advancing ACK: `rto_sync` from the run's own sample, `last_send_rto` and
  -- `urgent_sync` from the ACK stage, as on ESTABLISHED (`peerFin_est_bare_adv_procRowOk`);
  -- our FIN is not sent in CLOSE-WAIT, so the stage keeps its row (`peerFin_est_adv_ack_stage`).
  have hfin_nq : c.send.fin = .None ∨ c.send.fin = .Queued := by
    cases hf : c.send.fin with
    | None => exact Or.inl rfl
    | Queued => exact Or.inr rfl
    | Sent at' =>
      have h3 := (hmatch0.fin_sent_iff hft).1 at' hf
      rw [hcw_no_fin.2] at h3; cases h3
  -- Every entry of the old log is at or before now (the host clock).
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hadv_rto : c.send.una.val < ack.val →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    intro hadv
    obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
    rw [hack_eq] at hlo0 hhi0
    obtain ⟨huna2, hurg2, r_rt, -, r_uact, -, hobs⟩ :=
      peerFin_est_adv_ack_stage env (Or.inl (by rcases hfin_nq with hf | hf <;> simp [hf])) hlift hadv
        hhi0 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
        huna_eq] at h1
      exact h1
    have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
      unfold established
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1,
        env.peer_syn]
      have hsynA := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
      rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
        proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at hsynA
      rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
    -- The reaction of an advancing ACK takes no sample: none, or the SACK entry's loss record.
    have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
      intro e he
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨-, -, hor⟩ := hpinE hadv hent
        rw [hor] at he
        unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
          at he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · rfl
        · rfl
        · split at he
          · simp at he; subst he; rfl
          · simp at he
      · obtain ⟨-, -, hor⟩ := hpin hadv hent
        rw [hor] at he; cases he
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
      rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
    obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c)
        c' (procInc inc (Entry.received x m :: es)) ∧
          TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      rw [hes_split]
      refine And.imp id (fun h _ => h) ?_
      exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2_react hes2_nortt observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
    have hstill : ∀ z, outstanding (sndState inc.agreed
        (procInc inc (Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
        outstanding (sndState inc.agreed inc.proto) z = true := by
      intro z hz
      rw [proto_procInc] at hz
      have hws' : CwndOnly
          (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
        rw [← hes_split]; exact cwndOnly_proj hes
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
      have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
            (sndState inc.agreed inc.proto).iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
            (sndState inc.agreed inc.proto).nxt :=
        ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.1,
         (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.2⟩
      unfold outstanding at hz ⊢
      obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
      rw [hss_r.1] at his
      rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
      rw [hss0.2.1, hss0.2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hhi0 env.flight_le hin⟩
    have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hestAfter hes2_react
        hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
    have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
      exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft hfin_nq
        env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft) hiu
        hadv hhi0 huna_rx hes g_iss (by rw [htk.send_cold]; exact hurg2)
        (by rw [htk.send_cold]; exact r_uact)
    -- `karn_sync` (RFC 6298 section 3), as on ESTABLISHED: a marker the run clears with
    -- Timestamps off is covered by this ACK (`arrive_ack_with_karn_kept` on CLOSE-WAIT), so the
    -- run takes its sample, the first reaction entry; otherwise the marker and its history are
    -- the old row's (`advancing_ack_karn_received`).
    have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
      · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
        have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have := env.flight_le
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inr (Or.inr (Or.inr (Or.inl hcw))))
          hiu hadv hhi0 hlift hgo
        have hcov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have h1 : c'.karn.active = true := by
            rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
          rw [hcl.2.1] at h1; cases h1
        obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
        have hsent : c.karn.sent_at.val ≤ c.now.val := by
          rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
        have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
          and_self, ↓reduceIte, Option.map_some] at hsome
        obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
          (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
      · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
          (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
          (Nat.le_of_lt hadv) g_max (by rw [g_agr])
          (fun h1 h2 => by
            cases h3 : c.karn.active
            · rfl
            · exact absurd ⟨h1, h2, h3⟩ hcl)
          hes
    -- `retrans_timer_ge_lastSend` (RFC 6298 section 5.3): the timer is off, restarted at now
    -- plus the RTO, or the data is all acknowledged (`advancing_ack_retrans_timer`).
    have hrtge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hrto_le : (rtoAfter tcpEndpointConfig.rto
          (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
          (entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
          ≤ (c'.rtt.rto.val : Rat) := by
        rw [← hes_split]; exact (hrto' (by rw [hcw_st]; trivial)).1
      have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
          lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
            (UInt32.ofNat c'.send.una.val) = some (t0, r0) →
          r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
        intro _ hlt t0 r0 hls
        have hout0 : outstanding (sndState inc.agreed inc.proto)
            (UInt32.ofNat c'.send.una.val) = true := by
          unfold outstanding
          rw [hss0.2.1, hss0.2.2.1, huna_eq]
          rw [huna_eq, g_max] at hlt
          exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
            inRange32_of_lt_of_le hadv hlt env.flight_le⟩
        exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
      have htimer_disj : c'.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
            c'.timers.retransmit.val ∨
          c'.send.una = c'.send.max := by
        rcases r_rt with h1 | h2 | hfull
        · exact Or.inl (hrt_c2.trans h1)
        · exact Or.inr (Or.inl (by
            rw [hrt_c2]; simpa [TcpLayerTopCloseSpec.connRtoU64, htk.rtt] using h2))
        · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hestAfter
        hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
    exact ⟨hrto', hlast', hkarn', hurg', hrtge', hrtoEst'⟩
  -- The ACK, in range, and SND.UNA kept by an ACK of nothing new.
  obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
  rw [hack_eq0] at hlo0 hhi0
  have hstay_una : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := by
    intro hadv
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨hlo0, hhi0⟩
    obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -⟩ := hin2' hrange
    rw [htk.send, huna2]; simp [hadv]
  -- `retrans_sync`: on an ACK of new data as on ESTABLISHED (`advancing_ack_retrans_sync` from
  -- the ACK stage's restarted stall); on an ACK of nothing new the shared same-ACK walk
  -- (`same_ack_retrans_walk`, every open state) and `same_ack_retrans_sync_row`, as on CLOSING
  -- (`close_go_retrans_sync_stay`). The receive tail keeps the retransmission state, the send
  -- record (`FinTailKeep`) and the outstanding time.
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨huna2, -, -, r_lt, -, r_probe, -⟩ :=
        peerFin_est_adv_ack_stage env (Or.inl (by rcases hfin_nq with hf | hf <;> simp [hf])) hlift hadv
        hhi0 hgo
      have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
      by_cases hlt_m : ack.val < c.send.max.val
      · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
        have hmoved : ((sndState inc.agreed inc.proto).una !=
            (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
          have h1 : acksNew inc.agreed inc.proto x = true := by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack
              hgo hlift]
            exact decide_eq_true hadv
          unfold acksNew at h1
          rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
          simp only [bne_iff_ne, ne_eq]
          intro heq; rw [heq] at h1; omega
        exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
          (by rw [g_iss, huna_eq]; omega)
          (by rw [g_max, huna_eq]; have := env.flight_le; omega)
          hntw' hack rfl
          (by rw [htk.retrans, hru]; rfl)
          (by rw [htk.retrans]; exact hrr1)
          (fun hon => by
            have hon0 : c.idle = .On := by rw [← hidle']; exact hon
            rw [hos_eq, htk.retrans, hru]; exact hros hon0)
          (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
      · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
    · have k_una : c'.send.una = c.send.una := hstay_una hadv
      have hopen6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
          c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
        Or.inr (Or.inr (Or.inr (Or.inl hcw)))
      obtain ⟨w_zero, w_nz⟩ :=
        TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) hopen6 hgo hlift (Nat.le_of_not_lt hadv)
      have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
      have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
        dsimp only [Fld.holds] at hsnd ⊢
        intro h1 h2
        have h := hsnd h1 h2
        rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
          TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
      have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
      have hum' : c'.send.una.val ≤ c'.send.max.val := by rw [k_una, g_max]; exact env.una_le_max
      have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
      have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
        rw [proto_procInc inc x m []]; exact List.append_nil _
      have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
      rw [hp1, ha1] at hss1
      have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
      have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat c.send.una.val := by
        rw [hss1.2.1, k_una]
      have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
          decide (c'.send.window = 0#u64) := by
        have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
          hiu' hum'
        unfold zeroWindowRegime
        rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
        exact hadz
      exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
        (by rw [hcw]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max hidle'
        (by simpa only [decide_eq_true hiu] using hsa1) huna1
        (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
        (fun _ hz => by
          rw [htk.retrans, hos_eq]
          exact w_zero hiu (by rwa [htk.send] at hz))
        (fun h0 h1 => by
          rw [htk.retrans, hos_eq]
          exact w_nz.1 h0 (by rwa [htk.send] at h1))
        (fun before => (Nat.not_le_of_lt hiu before).elim)
  have hrlku :
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨h1, h2, h3, h4, -, h6⟩ := hadv_rto hadv
      exact ⟨h1, h2, h3, h4, h6⟩
    · have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        unfold established
        rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1, env.peer_syn]
        have hsynA := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
        rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
          proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)] at hsynA
        rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
      rw [hx0] at hestAfter ⊢
      exact peerFin_nonAdv_rto_last_karn_urgent (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestL hestAfter hes hes_nortt hrec.1.rto_est_sync
  -- `retrans_timer_ge_lastSend`: on an ACK of new data from `hadv_rto`; on an ACK of nothing
  -- new SND.UNA, its last send and the RTO are the old row's, and the timer is the old one or
  -- armed at now plus the old RTO by `handle_ece`, past the last send plus its RTO, as on
  -- CLOSING (`close_go_retrans_timer`); the ACK stage keeps its row (our FIN unsent).
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact (hadv_rto hadv).2.2.2.2.1
    · have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
        ⟨hlo0, hhi0⟩
      obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
          env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
      have hc2r : c2 = r := (r_after.1 (by rcases hfin_nq with hf | hf <;> simp [hf])).2
      obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
      have k_una : c'.send.una = c.send.una := hstay_una hadv
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hlog : entries (procInc inc (.received x m :: es)).log =
          (entries inc.log ++ [Entry.received x m]) ++ es := by
        rw [procInc_entries]; simp
      have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
      rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
        TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
          (entries inc.log) (Entry.received x m) _ trivial
          (synRtoReinit_false_of_established _ hestL), k_una] at last
      rw [k_una] at houts
      have hk_max := congrArg UScalar.val g_max
      have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
          true :=
        TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
          (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
      have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
      have hrto_old := ((hmatch0.rto_sync hft).1)
      have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
      rcases hrt with kept | armed
      · -- the old timer
        have hold : c.timers.retransmit ≠ seq.FAR := by
          rw [← kept, ← hrt']; exact running
        have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
        rw [hrt', kept]
        exact h0
      · -- armed at now plus the old RTO, or saturated at FAR
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        have deadline : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
            = r.timers.retransmit.val := by rw [armed]
        rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
          at deadline
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax, hfar] at deadline
        have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
          intro hv
          apply running
          rw [hrt']
          apply UScalar.eq_of_val_eq
          rw [hv, hfar]
        have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
        have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        rw [hrt']
        linarith [hr0', hrto_old]
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_closeWait_dup_ts_and_probes (l' := l ++ r_evs)
    (nm' := slotRecordId at_ c) (m := m) (es := es) hRows hslot hmatch0 env hcw hrfin hseg hrst hsyn
    hack hfin hverd hchecks.1 hchecks.2 hgo hrun htk hnow' (by rw [hrecv']) (by rw [hrecv'])
    (by rw [hcw_st]; intro h; cases h) (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  -- The zero-window probe answer (RFC 9293 section 3.8.6.1): from the old row's probe record
  -- (`RowReads.probe_sync`), the ACK stage's answer and the new row's window read against the
  -- log with the receive appended (`proc_zwp`); the receive tail keeps the answer and the window.
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_closeWait_dup_owed_sync hmatch0 env hft hiu
      (by obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_un)
      rfl hverd rfl
      ((hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hes hack_owed' (by rw [hrecv']) (by rw [hrecv'])
  have hrecv_f := peerFin_closeWait_dup_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (bts := bts) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0 env offers hcw hrfin hseg hrst hsyn hack hfin
    hchecks.1 hchecks.2 hgo hrun samp hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && rxInWin c arv.segment && ecnOn c) []
  have hpf_some : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    have h0 := (hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h))
    obtain ⟨_, _, _, _, _, hpf, -⟩ := h0
    exact hpf.trans hrfin
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry, accepted or let
  -- through by the zero-window allowance (no CE step there, RFC 3168 section 6.1.5).
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
      have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
        ((hadv_rto hadv).1 hft').1
      rw [procInc_entries] at hrto0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      obtain ⟨_, hst2, hrecv2, _, hun2, _, _, _, _⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
      have hc2cw : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
      have hc2tw : c2.state ≠ .TimeWait := by rw [hc2cw]; intro h1; cases h1
      have huna_eq : c'.send.una = ack := by rw [htk.send, hun2]; simp [hadv]
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
        rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
          huna_eq] at h1
        exact h1
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      -- The CE bit the tail takes: the run's on an accepted segment, none through the allowance.
      obtain ⟨ce0, hecn0, hcex0⟩ : ∃ ce0 : Bool,
          c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce0 ∧
          x.d.ceHonored = (ce0 && ecnOn c) := by
        rcases hverd with hv | hv
        · refine ⟨(if sackUsed c decoded sg arv.ce then arv.ce else false),
            peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks.1 hchecks.2 hgo hrun
              (by rw [hrecv2]; exact env.next_lim) hfromtw2, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
          rw [rxInWin_of_accept hv, Bool.and_true]
          exact (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
            (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
            (fun hc hecn =>
              TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
        · refine ⟨false,
            peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack hfin hv
              hchecks.1 hchecks.2 hgo hrun, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = (false && ecnOn c)
          simp only [rxInWin_of_outside hv, Bool.and_false, Bool.false_and]
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inr (Or.inr hcw))) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          hecn0 (fun _ => hrt_c2) (Or.inl hiu) rfl hcex0 rfl hlift hadv huna_rx hrb.ecn_off_quiet
          hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
          (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL hF)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inr (Or.inr (Or.inl hcw)))) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          hecn0 (fun _ => hrt_c2) (Or.inl hiu) rfl hcex0 rfl hlift hadv huna_rx hrb.ecn_off_quiet
          hrb.ecn_may_mark hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); accepted, or let through by the zero-window allowance
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
      rw [hes_eq]
      obtain ⟨_, _, hrecv2, -⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      obtain ⟨ce0, hecn0, hcex0⟩ : ∃ ce0 : Bool,
          c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce0 ∧
          x.d.ceHonored = (ce0 && ecnOn c) := by
        rcases hverd with hv | hv
        · refine ⟨(if sackUsed c decoded sg arv.ce then arv.ce else false),
            peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks.1 hchecks.2 hgo hrun
              (by rw [hrecv2]; exact env.next_lim) hfromtw2, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
          rw [rxInWin_of_accept hv, Bool.and_true]
          exact (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
            (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
            (fun hc hecn =>
              TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
        · refine ⟨false,
            peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack hfin hv
              hchecks.1 hchecks.2 hgo hrun, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = (false && ecnOn c)
          simp only [rxInWin_of_outside hv, Bool.and_false, Bool.false_and]
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        unfold established
        rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1, env.peer_syn]
        have hsynA := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
        rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
          proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)] at hsynA
        rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
      exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inr hcw)) hseg hsyn hfin hgo hlift hadv g_agr
        (hstay_una hadv) g_max hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        hecn0 (fun _ => hrt_c2) (fun htw => absurd htw hntw') hiss_max hestL hestAfter rfl hcex0 rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rw [hcw_st]; intro h0; cases h0) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        hrec.2.1.fast_una_le htk.congestion
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack hverd hactOk hgo htk
    (arv.ce && rxInWin c arv.segment)
    (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
    (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc]) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hcw]; intro h; cases h) hmatch0 env offers)
    (fun _ h => by cases h)
    (fun _ hnone => by
      cases h0 : peerFinSeq inc.agreed inc.proto with
      | none => rw [h0] at hpf_some; cases hpf_some
      | some _ => rw [h0] at hnone; cases hnone)
    hreact_full hrs hstep (Or.inl hcw_st) (by rw [hrecv']; exact hrfin) hnow' hfin' g_iss g_max
    g_uge g_agr g_ends g_set g_has g_lastw hnag' hop' htos' hhop' hkam' hutm'
    (by rw [hrecv']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun _ => Or.inl hrt_ack) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv_f hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env hopen hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hcw]; trivial)).2 hui with s | s | s | s <;>
        rw [hcw] at s <;> cases s)
  obtain ⟨-, -, -, -, w_ecap, -, -, w_eruns, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_ne, -⟩ := w_four hft
  refine ⟨?_, hrlku.2.2.2.2⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inl hcw_st) hack_owed' howes' hcms' (by rw [hrep'])
    (peerFin_ring_of_eq hRows hslot hopen hbuf_cw (by rw [hrecv']) (by rw [hrecv']))
    (by rw [hearly_eq]; exact w_ecap)
    (by rw [hearly_eq, hrecv', hbuf_cw]; exact w_eruns)
    (by rw [hrecv']) (by rw [hrecv']) (by rw [hrecv']) (by rw [hrecv']; exact o_ne)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_far, htwf_false⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        rcases hverd with hv | hv
        · obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
          obtain ⟨_, _, hrecv2, -⟩ :=
            open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
              (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
          have htail := peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1
        · have htail := peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack
            hfin hv hchecks.1 hchecks.2 hgo hrun
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_c2))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        rcases hverd with hv | hv
        · obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
          obtain ⟨_, _, hrecv2, -⟩ :=
            open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
              (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
          have htail := peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1
        · have htail := peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack
            hfin hv hchecks.1 hchecks.2 hgo hrun
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_c2))

/-- A row whose log reads synchronized after the arrival `x` has sent its SYN:
SND.MAX > ISS. With SND.MAX = ISS the row's log holds no SYN of ours
(`unsent_syn_no_syns`), so no ACK of it was processed (`synAcked = false`). This
covers SND.UNA = ISS, a FIN-WAIT-1 row left by a CLOSE in SYN-RECEIVED. -/
theorem peerFin_iss_lt_max_of_ready {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hready : established inc.agreed (inc.proto ++ [.received x]) = true) :
    c.send.iss.val < c.send.max.val := by
  by_contra hnot
  have heq : c.send.max.val = c.send.iss.val := by
    have := env.iss_le_una; have := env.una_le_max; omega
  have hnil : ourSyns (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
    exact (hmatch0.unsent_syn_no_syns hft heq).1
  have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed _ hnil
  unfold established at hready
  rw [hsa, Bool.and_false] at hready
  cases hready

/-- **A synchronizing arrival on a row whose SYN is unacknowledged acknowledges it**
(SND.UNA = ISS; the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left). The log after the arrival is
established only if its send state latched the ACK of our SYN, and the latch is set only by an
ACK that advances SND.UNA past ISS (`sndStep`; RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE:
"If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state"). The log's send state reads
the row's (`snd_sync`), and the advance is the row's (`peerFin_go_acks_new`). -/
theorem peerFin_adv_of_syn_unacked {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = true) :
    c.send.una.val < ack.val := by
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x : Rx, x = openRx c c.now.val bts arv .process ceHon q samp := ⟨_, rfl⟩
  rw [← hx] at hready
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hss0.2.2.2.1, hui]; simp
  have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
    hgo hlift ceHon q samp
  rw [← hx, decide_eq_false hn] at hnew
  have hactx : x.d.action = .process := by rw [hx]; rfl
  have hackx : x.seg.header.flags.ack = true := by rw [hx]; exact hack
  have hadvF : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      have h0 := hnew
      unfold acksNew at h0
      rw [(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x hactx hackx
        hiss_some).1, hc] at h0
      simp only [↓reduceIte] at h0
      rw [(Bool.and_eq_true_iff.mp hc).1] at h0
      cases h0
  have hS : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = false := by
    have e := (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x []
      (fun _ h => by cases h)).1
    rw [List.append_nil] at e
    rw [e]
    unfold sndStep
    simp only [hactx, beq_self_eq_true, hackx, hiss_some, Bool.and_self, ↓reduceIte, hsa0, hadvF,
      Bool.and_false, Bool.or_false]
  unfold established at hready
  rw [hS, Bool.and_false] at hready
  cases hready

/-- **State-sync and TIME-WAIT exactness for a bare in-order `<FIN>` on `FinWait1`**
(any SND.UNA, SND.UNA = ISS included; `hiss_max` from `peerFin_iss_lt_max_of_ready`): discharges `c'.state = .Closing ∨ c'.state = .TimeWait`,
`StateSyncAt`, `TwEntered` + `TwExactAt` (when our FIN is acknowledged), `c'.state = .TimeWait → c'.send.una = c'.send.max`,
and `c'.state = .Closing → c'.send.fin ≠ .None`. -/
theorem peerFin_finWait1_bare_state_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hiss_max : c.send.iss.val < c.send.max.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    (c'.state = .TimeWait → TwEntered c c' ∧ TwExactAt inc.agreed (inc.proto ++ [.received x]) c' ∧
      c'.send.una = c'.send.max) ∧
    (c'.state = .Closing → c'.send.fin ≠ .None) ∧
    (c'.state = .Closing → ∀ a : U64, seq.lift_seq c.send.una sg.ack = ok a →
      (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < a.val then a.val else c.send.una.val) > at'.val)
        | _ => false) = false) := by
  intro x
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨c5, c6, hc5_st, hrecv5, hsend5, hc5_now, -, hrun_fin, hc'6, -, htk, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, hfin_io, -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hnext5 : c5.recv.next = c.recv.next := by rw [hrecv5]
  have hrfin5 : c5.recv.fin = false := by rw [hrecv5]; exact hfresh
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, _, -, -, -, -, -, -⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := ⟨hlo, hhi⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_cases⟩ :=
    hin2' hrange
  have hfin_eq2 : c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfin_cases.1 h).2.2.2.2.2.1) (fun h => (hfin_cases.2 h).1 hfw1 |>.2.2.2.2.2.2.1)
  have h5fin : c5.send.fin = c.send.fin := by rw [hsend5]; exact hfin_eq2
  have h5una : c5.send.una = c2.send.una := by rw [hsend5]
  have h5max : c5.send.max = c.send.max := by rw [hsend5]; exact hmax2
  have h5una_ge : c.send.una.val ≤ c5.send.una.val := by rw [h5una, huna2]; split <;> omega
  have h5una_le : c5.send.una.val ≤ c.send.max.val := by rw [h5una, huna2]; split <;> [exact hhi; exact env.una_le_max]
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None := hmatch0.fin_in_closing (Or.inl hfw1)
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true := (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hfw1]; intro h; cases h)
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  have hnext5_eq : UInt32.ofNat c5.recv.next.val = rs0.next + UInt32.ofNat 0 := by
    have hadd0 : rs0.next + UInt32.ofNat 0 = rs0.next := by simp
    rw [hnext5, hadd0]
    obtain ⟨rs1, hrs1, hrn1, -⟩ := hmatch0.rcv_sync hft (by rw [hfw1]; intro h; cases h)
    rw [env.rcv] at hrs1; obtain rfl := Option.some.inj hrs1; exact hrn1.symm
  -- Determine whether our FIN is acknowledged by `c5.send.una`.
  have hofa_iff : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c.send.fin with | .Sent at' => decide (c5.send.una.val > at'.val) | _ => false) := by
    have hof_rx : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto :=
      (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c5.send.una.val := by
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have huna1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).1
      have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack hgo hlift
      rw [huna1, h5una, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have h0 : acksNew inc.agreed inc.proto x = true := by rw [hnew]; exact decide_eq_true hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false =>
          rw [hc] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
          rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h0; omega
        | true =>
          simp only [↓reduceIte, hadv]
          have hlif : ack.val % 4294967296 = sg.ack.val := by
            have hb2 : c.send.una.val < 2 ^ 62 := by
              have := env.una_le_max; have := env.max_lim
              rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; omega
            have hl := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hb2
            rw [hlift] at hl; simp only [Aeneas.Std.WP.spec_ok] at hl
            have hlt := sg.ack.hBounds; simp only [UScalarTy.U32_numBits_eq] at hlt
            have hlo0 : 4294967296 ≤ c.send.una.val := by
              have h1 := env.iss_lo; have h2 := env.iss_le_una
              rw [show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; decide] at h1; omega
            rw [hl]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
            split <;> omega
          change x.seg.header.ack = UInt32.ofNat ack.val
          have hxack : x.seg.header.ack = arv.segment.header.ack := rfl
          rw [hxack, hseg.ack]
          exact UInt32.ext (by simp; exact hlif.symm)
      · have h0 : acksNew inc.agreed inc.proto x = false := by rw [hnew]; exact decide_eq_false hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hadv]; exact env.snd_una
        | true =>
          rw [hc] at h0; simp only [↓reduceIte] at h0
          rw [(Bool.and_eq_true_iff.mp hc).1] at h0; cases h0
    unfold ourFinAcked; rw [hof_rx]
    cases hsf : c.send.fin with
    | None =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf); rw [h0]
    | Queued =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf); rw [h0]
    | Sent at' =>
      have h0 := (hmatch0.fin_sent_iff hft).1 at' hsf; rw [h0]; dsimp only
      rw [huna_rx]
      obtain ⟨hat_ge_una, hat_max⟩ := hfin_flight at' hsf
      have hdiff_lt : c.send.max.val - c.send.una.val ≤ 1073741826 := env.flight_le
      simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32]
      by_cases hgt : c5.send.una.val > at'.val
      · simp only [hgt, decide_true, decide_eq_true_eq]; omega
      · simp only [hgt, decide_false, decide_eq_false_iff_not]; omega
  -- Split on whether `c2.state = .FinWait2` (our FIN just got ACKed!) or `c2.state = .FinWait1`!
  cases hsf : c.send.fin with
  | Sent at' =>
    by_cases hgt : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
    · -- Our FIN is acknowledged: `c2.state = .FinWait2` → `c'.state = .TimeWait`!
      have h5st : c5.state = .FinWait2 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5gt : c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hofa_iff, hsf]; exact decide_eq_true h5gt
      have hof_some : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
        (hmatch0.fin_sent_iff hft).1 at' hsf
      obtain ⟨_, htw_ent6, hst_sync6, _, _, _, htw_ex6⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait2_fin
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
          (by rw [hnext5]; exact env.next_lim)
          hfin_io hnext5_eq hof_some hofa' (by rw [hc5_now]; rfl)
      have hst_tw : c'.state = .TimeWait := by rw [hc'6]; exact htw_ent6.state
      have htw_ent' : TwEntered c c' := by
        rw [hc'6]
        exact ⟨htw_ent6.state, htw_ent6.retransmit, htw_ent6.ack, htw_ent6.persist, htw_ent6.idle,
          by rw [htw_ent6.time_wait, hc5_now], htw_ent6.wake, htw_ent6.keep_alive,
          htw_ent6.user_timeout, by rw [htw_ent6.far, hc5_now]⟩
      have htw_ex' : TwExactAt inc.agreed (inc.proto ++ [.received x]) c' := by
        rw [hc'6]; exact htw_ex6
      have hum' : c'.send.una = c'.send.max := by
        obtain ⟨_, hat_max⟩ := hfin_flight at' hsf
        apply UScalar.eq_of_val_eq
        rw [htk.send, ← h5una, hmax2]
        omega
      refine ⟨Or.inr hst_tw, by rw [hc'6]; exact hst_sync6, fun _ => ⟨htw_ent', htw_ex', hum'⟩,
        (fun hcl => by rw [hst_tw] at hcl; cases hcl), (fun hcl => by rw [hst_tw] at hcl; cases hcl)⟩
    · -- Our FIN is NOT acknowledged: `c2.state = .FinWait1` → `c'.state = .Closing`!
      have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5ngt : ¬ c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
        rw [hofa_iff, hsf]; exact decide_eq_false h5ngt
      obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
          (by rw [hnext5]; exact env.next_lim)
          (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0; exact h5ngt)
          hfin_io hnext5_eq hac hofa'
      have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
      refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
        (fun htw => by rw [hst_cl] at htw; cases htw),
        (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
        (fun _ a ha => by
          rw [hlift] at ha
          obtain rfl := TcpLayerArrive.ok_inj ha
          exact decide_eq_false hgt)⟩
  | None => exact absurd hsf (hmatch0.fin_in_closing (Or.inl hfw1))
  | Queued =>
    have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf] at hst2; exact hst2
    have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [hofa_iff, hsf]
    obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
      TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
        (by rw [hnext5]; exact env.next_lim)
        (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0)
        hfin_io hnext5_eq hac hofa'
    have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
    refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
      (fun htw => by rw [hst_cl] at htw; cases htw),
      (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
      (fun _ _ _ => rfl)⟩

/-- **The ACK of our SYN on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS,
RFC 9293 section 3.10.7.4): our SYN and FIN are all that was sent (SND.MAX <= ISS + 2: no text
queued, `RowMatchesInc.syn_unacked_no_text`), so after the advancing ACK at most the FIN octet
is outstanding and the ACK check takes no SACK entry (`fw1_iss_ack_cong`). It keeps SMSS,
counts no duplicate ACK, leaves no fast recovery and no previous loss window
(`RowReads.fw1_syn_cong`), and keeps `recover` (`AckSackStage.advancing_recovery`: only a SACK
entry moves it). -/
theorem peerFin_fw1_iss_ack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack pos : U64}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hhi : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val) :
    c.send.max.val ≤ c.send.iss.val + 2 ∧
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
    c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
    c2.congestion.recover = c.congestion.recover ∧
    (ack.val ≤ c.send.iss.val + 1 →
      c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, sendRing, -, -, -, -, board, -, -, -, -, -, -, -, -, hConnected⟩ := wf0
  obtain ⟨issCycle, -, -, -, maxLimit, span, -, -, shift, -, -, -, -, -, -, -, rttConfig, rtt,
    -, -, -, -, -, -, -, congestion, -⟩ := hConnected hft
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hcong := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
  -- SND.MAX <= ISS + 2: no text queued (`syn_unacked_no_text`), the FIN octet at most
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  obtain ⟨hmss, hdup, hnf2, hprev, hepoch⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      hfw1 hui board sendRing congestion issCycle maxLimit shift rttConfig rtt flight
      hcong.not_fast hcong.prev_loss_zero hmax2 hlift hpos hlo hhi hadv
  -- `recover` moves only on a SACK entry, which leaves fast recovery on
  have flight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift ⟨hlo, hhi⟩ env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight'
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hc3
  have hrecover : c2.congestion.recover = c.congestion.recover := by
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage hadv with
      h | ⟨-, -, hfast, -⟩
    · rw [hcr]; exact h
    · rw [← hcr] at hfast; exact absurd hfast hnf2
  exact ⟨hmax2, hmss, hdup, hnf2, hprev, hrecover, hepoch⟩

#print axioms peerFin_fw1_iss_ack

/-- **`ProcRowOk` for the bare in-order `<FIN>` on `FinWait1`**, past our SYN or at SND.UNA = ISS
(a CLOSE in SYN-RECEIVED), where the arrival is the ACK of our SYN (`peerFin_adv_of_syn_unacked`;
its `snd_sync` is `go_snd_sync_syn`, its crossing check reads `RowReads.shift_off`, and the old log
holds no congestion record for `ecn_sync`) (`FinWait1 → Closing`, or `→ TimeWait` when the ACK also
covers our FIN): assembled through
`peerFin_procRowOk_of_match`. Our sent FIN is in flight (`close_fin_flight`); the state, its
TIME-WAIT entry and timer come from `peerFin_finWait1_bare_state_sync`; `retrans_sync` and
`retrans_timer_ge_lastSend` hold at `TimeWait` through `SND.UNA = SND.MAX`; `AdvReactionOk` and
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` are proved on a non-advancing ACK and
on an advancing one (from the ACK stage, in CLOSING and in TIME-WAIT; at SND.UNA = ISS as on
CLOSING, `close_go_rto_sync_synack`). `cong_sync` at SND.UNA = ISS is `synRecv_go_cong_sync`
(the old log holds no congestion record; the ACK takes no SACK entry, `peerFin_fw1_iss_ack`).
The rest is `hleaf`: the reaction, `cong_sync` past our SYN and `ecn_sync` on an ACK of nothing new;
the zero-window probe reading (`proc_zwp`), `retrans_sync` and `retrans_timer_ge_lastSend` at
`Closing` come from the ACK stage, which keeps its row while our FIN is unacknowledged. -/
theorem peerFin_finWait1_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs ∧
      (c.send.iss.val < c.send.una.val →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
  -- Past our SYN, or at SND.UNA = ISS (a CLOSE in SYN-RECEIVED), where the arrival is the ACK of
  -- our SYN (`peerFin_adv_of_syn_unacked`).
  have hsa : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    by_cases hui : c.send.una = c.send.iss
    · exact Or.inr hui
    · left
      have := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      omega
  have hadv_iss : c.send.una = c.send.iss → c.send.una.val < ack.val := fun hui =>
    peerFin_adv_of_syn_unacked hmatch0 env hft hiss_max hui hseg hack hgo hlift hready
  obtain ⟨hreact_or, hstep, hcongPast⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcongPast hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcongPast hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcongPast hpin hpinE
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, hstep, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  -- our sent FIN is the last octet and not yet acknowledged
  have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
    (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', hrfin',
      hearly0, hrep', hgen, _, _, _, hnow', _, _, hrq, _, _, _, _, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcl_tw, hst_sync, hTW, hcl_fin, hcl_nacked⟩ :=
    peerFin_finWait1_bare_state_sync hRows hslot hmatch0 env hfw1 hiss_max hflight hfresh hnoKept
      hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack', htw_kao', hon_pr, hpa_eq⟩ :=
    peerFin_bare_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
      samp hready (fun h2 => by rw [hfw1] at h2; cases h2) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hnss' : c'.state ≠ .SynSent := by
    rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- SND.UNA after the ACK check
  obtain ⟨ack1, hlift1, hlo1, hhi1⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift1
  have hack1 : ack1 = ack := (TcpLayerArrive.ok_inj hlift1).symm
  rw [hack1] at hlo1 hhi1
  obtain ⟨_, _, _, _, hun2', _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
  have huna_syn : c.send.una = c.send.iss → c'.send.una = ack := fun hui => by
    rw [htk.send, hun2']; simp [hadv_iss hui]
  have hiss_una' : c.send.iss.val < c'.send.una.val := by
    rcases hsa with hiu | hui
    · have := g_uge; omega
    · rw [huna_syn hui]; have := hadv_iss hui; have := congrArg UScalar.val hui; omega
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    rcases hsa with hiu | hui
    · have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
        (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
      rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
      exact h0
    · -- the ACK of our SYN (`go_snd_sync_syn`), with the send shift in force read off the log
      -- (`snd_shift_now`, `RowReads.shift_off`)
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (List.mem_of_getLast? hlast)
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
      have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
        TcpLayerTopCloseArriveClosingGoRest.snd_shift_now hR hlast hmatch0 hft
          (by rw [hfw1]; intro h0; cases h0)
          (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
            hmatch0.not_ended hph)
          (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hrec.2.1.shift_off
      exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es)
        env hmatch0 hft hui hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send hes
        (by rw [huna_syn hui]; exact hadv_iss hui) hft' hlt
  -- The advancing ACK past our SYN: `rto_sync` from the run's own sample, `last_send_rto`,
  -- `karn_sync` and `urgent_sync` from the ACK stage, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`). The ACK stage leaves its row (CLOSING) or, when this
  -- ACK covers our FIN, moves it to FIN-WAIT-2 keeping its send state, RTT state and Karn
  -- marker (`peerFin_est_adv_ack_stage`); the acknowledged offset of the old log is
  -- SND.UNA - ISS - 1 with our FIN queued, unsent or sent and unacknowledged.
  have hadv_rto : c.send.una.val < ack.val →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    intro hadv
    by_cases hui : c.send.una = c.send.iss
    · -- SND.UNA = ISS: the ACK of our SYN, as on CLOSING (`close_go_rto_sync_synack`,
      -- `close_go_last_send_rto`, `close_go_karn_sync_adv`). The old log is not established;
      -- the ACK takes no SACK entry (`peerFin_fw1_iss_ack`), so its reaction is the
      -- congestion record and the ECN-Echo cut at most, with no sample.
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have huna_eq : c'.send.una = ack := huna_syn hui
      have hsnd_new := hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at hsnd_new
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        exact hsnd_new.2.1.trans (by rw [huna_eq])
      have hsaNew : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        refine hsnd_new.2.2.2.1.trans ?_
        rw [g_iss, huna_eq]
        exact decide_eq_true (by have := congrArg UScalar.val hui; omega)
      have hnest : established inc.agreed inc.proto = false := by
        unfold established; rw [hss0.2.2.2.1, hui]; simp
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
      obtain ⟨-, -, -, hnf2, -, -⟩ :=
        peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
      obtain ⟨-, -, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
        rw [hes2_eq]; exact burstEs_nortt (fun e he => by rw [hor] at he; cases he)
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      -- `rto_sync`: the ACK check ends the handshake's RTT state (`begin_data`) and observes
      -- the ACK's sample on that row, which the receive tail keeps
      obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
            TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step2, c2', hrun2, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight'
        rw [hgo] at hrun2
        obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
        obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
        have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := htk.rtt
        rw [← hc2, ← e_rtt] at obs
        have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
        have hnative : optRtt =
            (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
              fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
          exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
        rw [hes_split]
        refine And.imp id (fun h _ => h) ?_
        exact (TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
          hmatch0 hft hnest hestAfter hes2_react hes2_nortt began cfg obs htvx hnative
          (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
      -- `last_send_rto`: every last send's RTO is at most the RTO now (`lastSend_rto_le`)
      have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        rw [hes_split]
        have hlog : entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log =
            entries inc.log ++ Entry.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2) := by
          rw [procInc_entries]
        dsimp only [Fld.holds]
        intro _ _ y t0 r0 _ hls
        rw [hlog] at hls ⊢
        exact TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _
          (TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            htr0.1 hes2_react) y t0 r0 hls
      -- `urgent_sync` (RFC 9293 section 3.7.5): nothing of the stream was acknowledged before
      have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨-, hurg2, -, -, r_uact, -, -⟩ :=
          peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
        have hold_off : ackedStreamOffset inc.agreed inc.proto =
            c.send.una.val - (c.send.iss.val + 1) := by
          have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
            rw [hss0.2.2.2.1, hui]; exact decide_eq_false (Nat.lt_irrefl _)
          have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
            htr0.1 htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hsa0
          change ackedStreamOffset inc.agreed inc.proto = 0 at h0
          rw [h0]
          have := congrArg UScalar.val hui
          omega
        exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft
          hold_off env.una_le_max env.flight_le (Or.inr ⟨hui, hsaNew⟩) hadv hhi1 huna_rx hes g_iss
          (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
      -- `karn_sync` (RFC 6298 section 3): a marker the run clears with Timestamps off is
      -- covered by this ACK (`arrive_ack_with_karn_kept_syn`), so the run takes its sample, the
      -- first reaction entry; otherwise the marker and its history are the old row's
      -- (`advancing_ack_karn_received` on `arrive_ack_with_advancing_karn_spec`).
      have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step3, c3, hrun3, s_karn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' hadv
        rw [hgo] at hrun3
        obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        rw [← hc3] at s_karn
        by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
        · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
          have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack c.recv.next env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hui hadv
            hhi1 hlift hpos hgo
          have hcov : c.karn.seq.val ≤ ack.val := by
            by_contra hlt
            have h1 : c'.karn.active = true := by
              rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
            rw [hcl.2.1] at h1; cases h1
          obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hnow]; omega
          have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
            TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
              (by rw [hcs_nm]; simp)
          have hsent : c.karn.sent_at.val ≤ c.now.val := by
            rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
          have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps)
            hadv htv tv htv
          simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
            and_self, ↓reduceIte, Option.map_some] at hsome
          obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
          exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
            hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
            (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
        · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
            (bufLaw laws) (runsLaw laws) hmatch0 hft s_karn htk.karn (by rw [huna_eq])
            (Nat.le_of_lt hadv) g_max (by rw [g_agr])
            (fun h1 h2 => by
              cases h3 : c.karn.active
              · rfl
              · exact absurd ⟨h1, h2, h3⟩ hcl)
            hes
      exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
    have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right hui
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    obtain ⟨huna2, hurg2, -, -, r_uact, -, hobs⟩ :=
      peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
        huna_eq] at h1
      exact h1
    have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
    -- Every entry of the old log is at or before now (the host clock).
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    -- The reaction of an advancing ACK takes no sample: none, or the SACK entry's loss record.
    have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
      intro e he
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨-, -, hor⟩ := hpinE hadv hent
        rw [hor] at he
        unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
          at he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · rfl
        · rfl
        · split at he
          · simp at he; subst he; rfl
          · simp at he
      · obtain ⟨-, -, hor⟩ := hpin hadv hent
        rw [hor] at he; cases he
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
      rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
    obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c)
        c' (procInc inc (Entry.received x m :: es)) ∧
          TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      rw [hes_split]
      refine And.imp id (fun h _ => h) ?_
      exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2_react hes2_nortt observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
    have hstill : ∀ z, outstanding (sndState inc.agreed
        (procInc inc (Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
        outstanding (sndState inc.agreed inc.proto) z = true := by
      intro z hz
      rw [proto_procInc] at hz
      have hws' : CwndOnly
          (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
        rw [← hes_split]; exact cwndOnly_proj hes
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
      have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
            (sndState inc.agreed inc.proto).iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
            (sndState inc.agreed inc.proto).nxt :=
        ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.1,
         (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.2⟩
      unfold outstanding at hz ⊢
      obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
      rw [hss_r.1] at his
      rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
      rw [hss0.2.1, hss0.2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hhi1 env.flight_le hin⟩
    have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hestAfter hes2_react
        hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
    -- `urgent_sync` (RFC 9293 section 3.7.5) from the old log's acknowledged offset.
    have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
      have hsmb := hRows.send_max_le_buf at_ c hslot hft
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos,
        -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
      have hts : textStart c = c.send.una.val := by unfold textStart; omega
      have hold_off : ackedStreamOffset inc.agreed inc.proto =
          c.send.una.val - (c.send.iss.val + 1) := by
        cases hf : c.send.fin with
        | Sent at' =>
          obtain ⟨hua, hmx⟩ := hflight at' hf
          exact TcpLayerTopCloseArriveClosingGoReplies.ackedStreamOffset_eq_of_finSent
            (bufLaw laws) (runsLaw laws) htr0 hmatch0 hft hf hiu hua ((hfinpos at' hf).1 hua) hmx
            env.flight_le
        | None =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inl hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
        | Queued =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inr hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
      exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off
        env.una_le_max env.flight_le (Or.inl hiu) hadv hhi1 huna_rx hes g_iss
        (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
    -- `karn_sync` (RFC 6298 section 3), as on CLOSE-WAIT: a marker the run clears with
    -- Timestamps off is covered by this ACK (`arrive_ack_with_karn_kept` on FIN-WAIT-1), so the
    -- run takes its sample, the first reaction entry; otherwise the marker and its history are
    -- the old row's (`advancing_ack_karn_received`).
    have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
      · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
        have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have := env.flight_le
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hiu hadv hhi1
          hlift hgo
        have hcov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have h1 : c'.karn.active = true := by
            rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
          rw [hcl.2.1] at h1; cases h1
        obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
        have hsent : c.karn.sent_at.val ≤ c.now.val := by
          rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
        have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
          and_self, ↓reduceIte, Option.map_some] at hsome
        obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
          (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
      · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
          (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
          (Nat.le_of_lt hadv) g_max (by rw [g_agr])
          (fun h1 h2 => by
            cases h3 : c.karn.active
            · rfl
            · exact absurd ⟨h1, h2, h3⟩ hcl)
          hes
    exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
  have hrlku :
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact hadv_rto hadv
    · -- an ACK that moves nothing: past our SYN, since at SND.UNA = ISS the arrival acknowledges it
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        have hss0 := hmatch0.snd_sync hft hiss_max
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
      rw [hx0] at hestAfter ⊢
      exact peerFin_nonAdv_rto_last_karn_urgent (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestL hestAfter hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_bare_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hroom hseg hrst hsyn
    hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun htk hnow' hedge' (by omega)
    hnss' (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hclosing_of : c'.state ≠ .TimeWait → c'.state = .Closing := fun hntw =>
    hcl_tw.resolve_right hntw
  -- The zero-window probe answer out of TIME-WAIT (RFC 9293 section 3.8.6.1), as on CLOSE-WAIT
  -- (`proc_zwp`).
  have hzwp_open : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by
      rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      hzwp_open
  have hmono_rn : c.recv.next.val ≤ c'.recv.next.val := by rw [hnext']; omega
  have hcap_rn : c'.recv.next.val ≤ c.recv.edge.val := by
    have : c.recv.next.val < c.recv.edge.val := hroom; rw [hnext']; omega
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact peerFin_bare_owed_sync hmatch0 env hft
        (fun h => by
          obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have := congrArg UScalar.val h; omega)
        rfl hverd hes hack_owed' hmono_rn hcap_rn hedge'
    · -- At SND.UNA = ISS the old log is synchronized (`phase_eq`) but not established, so it holds
      -- our FIN (`phase`), and a log with our FIN owes no <SYN,ACK> (`RowReads.synack_head`).
      have hnoSynAck : Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
        intro hown
        have hnone := (hrec.2.1.synack_head hft (by rw [hfw1]; intro h0; cases h0) hown).1
        have hph : phase inc.agreed inc.proto = .synchronized := by
          rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
        have hnest : established inc.agreed inc.proto = false := by
          have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
          unfold established; rw [hsa0, hui]; simp
        unfold phase at hph
        rw [hnest, hnone] at hph
        simp only [Bool.false_or, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at hph
        split_ifs at hph
      intro _ r hr
      obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl hverd env.phase hmatch0.not_ended
      change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
      rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ (cwndOnly_proj hes),
        howed] at hr
      rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _⟩ | ⟨rfl, -⟩
      · refine Or.inl ⟨n, rfl, hack_owed',
          (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).1, ?_⟩
        rw [hedge']
        exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).2
      · exact Or.inr (Or.inl ⟨rfl, hack_owed'⟩)
      · exact absurd hr hnoSynAck
  -- At CLOSING (our FIN unacknowledged, so the ACK stage keeps its row): `retrans_sync` and
  -- `retrans_timer_ge_lastSend` as on CLOSE-WAIT (`peerFin_closeWait_dup_procRowOk`): on an ACK
  -- of new data from the ACK stage (`advancing_ack_retrans_sync`, `advancing_ack_retrans_timer`);
  -- on an ACK of nothing new the same-ACK walk and the stage's kept-or-armed timer.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hclose_rt : c'.state = .Closing →
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    intro hcl
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hnacked := hcl_nacked hcl ack hlift
    obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
    rw [hack_eq0] at hlo0 hhi0
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨hlo0, hhi0⟩
    have hntw' : c'.state ≠ .TimeWait := by rw [hcl]; intro h; cases h
    have hft' : HasFourTuple c'.state := by rw [hcl]; trivial
    have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
    obtain ⟨-, hout_since⟩ := peerFin_bare_early_and_outstanding hRows hslot env
      (Or.inr (Or.inl hfw1)) hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd
      hchecks.1 hchecks.2 hgo hrun
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨huna2, -, r_rt, r_lt, -, r_probe, -⟩ :=
        peerFin_est_adv_ack_stage env (Or.inl hnacked) hlift hadv hhi0 hgo
      have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
      -- retransmission state
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hlt_m : ack.val < c.send.max.val
        · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
          have hmoved : ((sndState inc.agreed inc.proto).una !=
              (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
            have h1 : acksNew inc.agreed inc.proto x = true := by
              rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg
                hack hgo hlift]
              exact decide_eq_true hadv
            unfold acksNew at h1
            rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
            simp only [bne_iff_ne, ne_eq]
            intro heq; rw [heq] at h1; omega
          exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
            (by rw [g_iss, huna_eq]; have := env.iss_le_una; omega)
            (by rw [g_max, huna_eq]; have := env.flight_le; omega)
            hntw' hack rfl
            (by rw [htk.retrans, hru]; rfl)
            (by rw [htk.retrans]; exact hrr1)
            (fun hon => by
              have hon0 : c.idle = .On := by rw [← hidle']; exact hon
              rw [hout_since, htk.retrans, hru]; exact hros hon0)
            (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
        · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
      -- retransmission timer
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hrto' := (hadv_rto hadv).1
      have htimer_disj : c'.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
            c'.timers.retransmit.val ∨
          c'.send.una = c'.send.max := by
        rcases r_rt with h1 | h2 | hfull
        · exact Or.inl (hrt_c2.trans h1)
        · exact Or.inr (Or.inl (by
            rw [hrt_c2]; simpa [TcpLayerTopCloseSpec.connRtoU64, htk.rtt] using h2))
        · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
      refine ⟨hret, ?_⟩
      rcases hsa with hiu | _hui
      · -- past our SYN: the old log is established (`advancing_ack_retrans_timer`)
        have hestL : established inc.agreed inc.proto = true := by
          unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
        have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
          intro e he
          by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
          · obtain ⟨-, -, hor⟩ := hpinE hadv hent
            rw [hor] at he
            unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
              at he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | he
            · rfl
            · rfl
            · split at he
              · simp at he; subst he; rfl
              · simp at he
          · obtain ⟨-, -, hor⟩ := hpin hadv hent
            rw [hor] at he; cases he
        have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
          rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
        have hrto_le : (rtoAfter tcpEndpointConfig.rto
            (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
            (entries (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
            ≤ (c'.rtt.rto.val : Rat) := by
          rw [← hes_split]; exact (hrto' hft').1
        have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
            lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
              (UInt32.ofNat c'.send.una.val) = some (t0, r0) →
            r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
          intro _ hlt t0 r0 hls
          have hout0 : outstanding (sndState inc.agreed inc.proto)
              (UInt32.ofNat c'.send.una.val) = true := by
            unfold outstanding
            rw [hss0.2.1, hss0.2.2.1, huna_eq]
            rw [huna_eq, g_max] at hlt
            exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
              inRange32_of_lt_of_le hadv hlt env.flight_le⟩
          exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
        rw [hes_split]
        exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready
          hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
      · -- the ACK of our SYN (SND.UNA = ISS), as on CLOSING (`close_go_retrans_timer_synack`):
        -- SND.UNA's last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its
        -- RTO is at most the RTO now (`lastSend_rto_le`), at most the row's (`rto_sync`).
        have hlog : entries (procInc inc (.received x m :: es)).log =
            entries inc.log ++ Entry.received x m :: es := by
          rw [procInc_entries]
        have hshape : ShapeOk (entries inc.log) := by
          obtain ⟨_, -, -, het0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
          exact het0.1
        have hshape' : ShapeOk (entries (procInc inc (.received x m :: es)).log) := by
          rw [hlog, hes_split]
          exact TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            hshape hes2_react
        have hnosent : ∀ e ∈ Entry.received x m :: es, ∀ x' n', e ≠ .sent x' n' := by
          intro e he x' n' heq
          subst heq
          rcases List.mem_cons.mp he with h0 | h0
          · cases h0
          · rcases hes _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
              cases h'
        dsimp only [Fld.holds]
        intro _ running houts t0 r0 last
        have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0 last
        have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := le_trans hr0 (hrto' hft').1
        rw [hlog] at last
        obtain ⟨_r1, h1⟩ :=
          TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        rcases htimer_disj with afar | deadline | full
        · exact absurd afar running
        · rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
            at deadline
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR, core.num.U64.MAX, U64.rMax]
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            simp [U64.max, U64.numBits]
          rw [hmax, hfar] at deadline
          have below : c'.timers.retransmit.val < 18446744073709551616 := by
            have := UScalar.hmax c'.timers.retransmit
            rw [UScalarTy.U64_numBits_eq] at this
            exact this
          have notFar : c'.timers.retransmit.val ≠ 18446744073709551615 := by
            intro hv
            apply running
            apply UScalar.eq_of_val_eq
            rw [hv, hfar]
          have restart : t0 + c'.rtt.rto.val ≤ c'.timers.retransmit.val := by omega
          have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c'.timers.retransmit.val : Rat) :=
            Nat.cast_le.mpr restart
          push_cast at cast
          linarith
        · rw [full] at houts
          exact absurd houts (Nat.lt_irrefl _)
    · -- an ACK that moves nothing: past our SYN, since at SND.UNA = ISS the arrival acknowledges it
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have k_una : c'.send.una = c.send.una := by
        obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hfl
        rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
        rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -⟩ := hin2' hrange
        rw [htk.send, huna2]; simp [hadv]
      -- retransmission state: the same-ACK walk
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨w_zero, w_nz, -⟩ :=
          TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
            (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift
            (Nat.le_of_not_lt hadv)
        have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
            (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
          dsimp only [Fld.holds] at hsnd ⊢
          intro h1 h2
          have h := hsnd h1 h2
          rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
            TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
        have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
        have hum' : c'.send.una.val ≤ c'.send.max.val := by
          rw [k_una, g_max]; exact env.una_le_max
        have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
        have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
          rw [proto_procInc inc x m []]; exact List.append_nil _
        have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
        rw [hp1, ha1] at hss1
        have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
          rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
        have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
            UInt32.ofNat c.send.una.val := by
          rw [hss1.2.1, k_una]
        have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
            decide (c'.send.window = 0#u64) := by
          have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
            hiu' hum'
          unfold zeroWindowRegime
          rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
          exact hadz
        exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
          (by rw [hfw1]; intro h; cases h) env.iss_le_una env.una_le_max env.flight_le k_una g_max
          hidle' (hsa1.trans (decide_eq_true hiu).symm) huna1
          (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
          (fun _ hz => by
            rw [htk.retrans, hout_since]
            exact w_zero hiu (by rwa [htk.send] at hz))
          (fun h0 h1 => by
            rw [htk.retrans, hout_since]
            exact w_nz h0 (by rwa [htk.send] at h1))
          (fun early => (Nat.not_le_of_gt hiu early).elim)
      refine ⟨hret, ?_⟩
      -- retransmission timer: the stage's kept-or-armed timer
      obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
          env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
      have hc2r : c2 = r := (r_after.1 hnacked).2
      obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hlog : entries (procInc inc (.received x m :: es)).log =
          (entries inc.log ++ [Entry.received x m]) ++ es := by
        rw [procInc_entries]; simp
      have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
      rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
        TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
          (entries inc.log) (Entry.received x m) _ trivial
          (synRtoReinit_false_of_established _ hestL), k_una] at last
      rw [k_una] at houts
      have hk_max := congrArg UScalar.val g_max
      have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
          true :=
        TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
          (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
      have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
      have hrto_old := ((hmatch0.rto_sync hft).1)
      have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
      rcases hrt with kept | armed
      · have hold : c.timers.retransmit ≠ seq.FAR := by
          rw [← kept, ← hrt']; exact running
        have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
        rw [hrt', kept]
        exact h0
      · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        have deadline :
            (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
              = r.timers.retransmit.val := by rw [armed]
        rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
          at deadline
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax, hfar] at deadline
        have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
          intro hv
          apply running
          rw [hrt']
          apply UScalar.eq_of_val_eq
          rw [hv, hfar]
        have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
        have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        rw [hrt']
        linarith [hr0', hrto_old]
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).1
    · have hum' := (hTW htw).2.2
      exact fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).2
    · have hum' := (hTW htw).2.2
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := peerFin_bare_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom hseg
    hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready hirs' hedge' hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && ecnOn c) []
  -- At SND.UNA = ISS the old log is not established and holds no congestion record
  -- (`congestionNow_none_of_not_established`).
  have hcongNone : c.send.una = c.send.iss → congestionNow (entries inc.log) = none := by
    intro hui
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
      unfold established; rw [hsa0, hui]; simp
    have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest (entries inc.log).length
    rwa [List.take_length] at h0
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry into recovery.
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by
        rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
        ((hadv_rto hadv).1 hft').1
      rw [procInc_entries] at hrto0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      obtain ⟨_, hst2, hrecv2, _, hun2, _, _, _, _⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
      have hc2open : c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
        cases hsf : c.send.fin with
        | Sent at' =>
          simp only [hfw1, hsf] at hst2
          by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
          · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr hst2
          · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inl hst2
        | None | Queued => simp only [hfw1, hsf] at hst2; exact Or.inl hst2
      have hc2tw : c2.state ≠ .TimeWait := by
        rcases hc2open with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have huna_eq : c'.send.una = ack := by rw [htk.send, hun2]; simp [hadv]
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
        rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
          huna_eq] at h1
        exact h1
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id fun hui => ⟨hcongNone hui, hready⟩) rfl hcex rfl
          hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
          (fun hF => by
            rcases hsa with hiu | hui
            · have hss0 := hmatch0.snd_sync hft hiss_max
              exact TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
                (by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl) hF
            · exact absurd hent.1 (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift
                hpos hlo1 hhi1 hadv).2.2.2.1)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id hcongNone) rfl hcex rfl hlift hadv huna_rx
          hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); SND.UNA stays past ISS
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
      rw [hes_eq]
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft hiss_max).2.2.2.1, decide_eq_true hiu]; rfl
      have k_una : c'.send.una = c.send.una := by rw [htk.send, hun2']; simp [hadv]
      obtain ⟨_, _, hrecv2, -⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hfin hgo hlift hadv g_agr k_una g_max
        hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (fun htw => (hTW htw).1.retransmit) hiss_max hestL hready rfl
        hcex rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        hrec.2.1.fast_una_le htk.congestion
  -- `cong_sync`: past our SYN from `hleaf`; at SND.UNA = ISS the ACK of our SYN on an
  -- unestablished log (`synRecv_go_cong_sync`), which takes no SACK entry (`peerFin_fw1_iss_ack`).
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact hcongPast hiu
    have hadv := hadv_iss hui
    have hss0 := hmatch0.snd_sync hft hiss_max
    obtain ⟨-, hmss2, hdup2, hnf2, hprev2, hrecover2, -⟩ :=
      peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
    obtain ⟨hoc, hoe, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
    have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
        [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩] ++
        TcpLayerTopDataProcBurst.optCwnd
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
      show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
      rw [hoc, hoe, hor, burstEs_some_eq]
    have hcongR := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      unfold established; rw [hss0.2.2.2.1, hui]; simp
    have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
      TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
        htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest
    have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
      htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest hmatch0.no_pending_obl
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c'.send.una.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at h1
      exact h1
    have hnew : acksNew inc.agreed inc.proto x = true := by
      rw [peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env
        (by rw [hss0.1]; rfl) hseg hack hgo hlift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
      rw [g_lastw]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    rw [hes_eq]
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0 hrec.1 hft
      (by rw [hfw1]; intro h0; cases h0) hcongR.mss_eq hcongR.prev_loss_zero noLoss noCong hui
      (by have := env.flight_le; omega) rfl hack hnew huna_rx
      (by rw [huna_syn hui]; exact hadv) (Nat.le_trans g_un g_nm) g_max g_agr g_ends
      (by rw [htk.congestion]; exact hmss2) (by rw [htk.congestion]; exact hdup2)
      (by rw [htk.congestion]; exact hnf2)
      (by rw [htk.send_cold, hprev2, hcongR.prev_loss_zero])
      (fun _ => by rw [htk.congestion]; exact hrecover2) g_has hlastw
  -- an active epoch after the ACK of our SYN means TIME-WAIT: an ACK at most ISS + 1 keeps the
  -- epoch of a row whose SYN is unacknowledged (inactive, `rowCubicSync`), one at ISS + 2
  -- acknowledges our FIN at ISS + 1, which CLOSING excludes (`hcl_nacked`)
  have hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait := by
    intro hui active
    rcases hcl_tw with hcl | htw
    · exfalso
      have hadv := hadv_iss hui
      have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      by_cases hai : ack.val ≤ c.send.iss.val + 1
      · obtain ⟨-, -, -, -, -, -, epoch⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          (epoch hai c2Active)
        have := sync.2.2.2.1
        omega
      · have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
        have nacked := hcl_nacked hcl ack hlift
        cases hf : c.send.fin with
        | Sent at' =>
          rw [hf] at nacked
          have hat := (hflight at' hf).2
          simp only [hadv, ↓reduceIte] at nacked
          have hgt : ack.val > at'.val := by omega
          simp [hgt] at nacked
        | None =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
        | Queued =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
    · exact htw
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env offers
      (fun hfw1' hu =>
        TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hfw1' hu))
    (fun _ h => by cases h)
    (fun _ _ uOff hu _ _ => by rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto _ hurg] at hu; cases hu)
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' (by rw [hunack']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun hntw => Or.inl (hntw_t hntw).2.1) (fun htw => (hTW htw).1.retransmit) (fun htw => (hTW htw).1.ack)
    htw_kao' (fun htw => (hTW htw).2.2) hcl_fin
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env hopen hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    hsynEpoch
  obtain ⟨hearly_rows, _⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inr (Or.inl hfw1))
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hearly_rows]; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro htw
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact (hTW htw).2.1
  refine ⟨?_, hrlku.2.2.2.2⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' (by rw [hrep']) (peerFin_ring_of_eq hRows hslot hopen
      (hbuf_k.trans (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg _ _ hgo).1)
      hedge' (by omega))
    hearly_cap hearly_runs hirs' hedge' (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h0 => by rcases h0 with h0 | h0 <;> rcases hcl_tw with h1 | h1 <;>
        rw [h1] at h0 <;> cases h0),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w htw_ex
    (fun hntw => ⟨(hntw_t hntw).2.2.2.1, (hntw_t hntw).2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

end PerSlice

/-! ## Section 4: Minimal `PeerFinGoLeafResidual` & Drop-in Assembly -/

section LeafResidual

/-- A row with keep-alive and user timeout off has no unanswered probes: the slot
invariant reads `idle = Off` as both off, and the row reads keep the probe count at
zero with keep-alive off (`RowReads.ka_off_probes`). -/
theorem peerFin_hpr_off {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (four : HasFourTuple c.state) (hrec : RowRecords (runsLaw laws) c inc) :
    c.idle = .Off → c.probes_unanswered = 0#u8 := by
  intro hid
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_iff, -⟩ := wf0
  exact hrec.2.1.ka_off_probes four (o_iff.mp hid).1

/-- **Minimal leaf residual for `PeerFinGoInputsResidual`**: replaces the monolithic 34-outer +
59-`RowMatchesInc` `ProcRowOk` obligations on `closeWait_dup`, `est_bare_adv`, `est_bare_same_ack`,
and `bare_in_order_fw` (`FinWait2 → TimeWait`, `Established` old-ACK) with only the narrow
unproved leaf fields (`hpr_off` comes from `peerFin_hpr_off` over the `RowRecords` premise):
- `closeWait_dup_leaf` (accepted, or the zero-window allowance): only `AdvReactionOk` and
  `ReactionStep` — `cong_sync` comes from `peerFin_cong_sync_pinned`, `hzwp` comes from `proc_zwp`, `owed_sync` is
  100% unconditional, `AdvReactionOk` + `rto/last/karn/urgent` are discharged on non-advancing,
  `rto/last/karn/urgent` on advancing, and `retrans_sync` and `retrans_timer_ge_lastSend` on both;
- `est_bare_adv_leaf`: only `AdvReactionOk` and `ReactionStep` — `cong_sync`
  (`peerFin_cong_sync_pinned`), `ecn_sync`, `rto_sync`, `karn_sync`, `urgent_sync`,
  `retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend` and `hzwp` are discharged;
- `est_bare_same_ack_leaf` & `est_bare_old_ack_leaf`: only `cong_sync`, `ecn_sync`,
  `ReactionStep`, at the fixed witnesses (no congestion record; `entryReaction` on a SACK
  entry, `quietReaction` otherwise) — the reactions, `hzwp`, `AdvReactionOk` (on
  `optCong = none, emitCwndRed = false`), `rto_sync`, `last_send_rto`, `karn_sync`,
  `urgent_sync`, `retrans_sync` and `retrans_timer_ge_lastSend` are 100% discharged;
- `finWait2_bare_leaf`: only `ReactionStep`, at the fixed witnesses
  (no congestion record, `quietReaction` after the receive) — `cong_sync`, `ecn_sync`, the reactions,
  `c.send.una = c.send.max`, `AdvReactionOk`, `rto_sync`, `last_send_rto`, `karn_sync`,
  `urgent_sync`, `retrans_sync`, `retrans_timer_ge_lastSend`, `time_wait_exact`, `tw_una_max`,
  `tw_probe_clear`, `tw_retransmit_clear` are ALL discharged (57/59 `RowMatchesInc` fields!);
- `finWait1_bare_leaf`: bare in-order `<FIN>` on `FinWait1` past our SYN, through
  `peerFin_finWait1_procRowOk`: only the reaction (`cong_sync` from `peerFin_cong_sync_pinned`, the
  zero-window probe reading at `Closing` from `proc_zwp`);
- `finWait1_bare`: bare in-order `<FIN>` on `FinWait1` at `SND.UNA = ISS`: `AdvReactionOk` only
  (the reaction list is empty: the ACK of our SYN takes no SACK entry, `peerFin_fw1_iss_ack`;
  `ProcRowOk` is `peerFin_finWait1_procRowOk`'s, `cong_sync` through `synRecv_go_cong_sync`);
- `other_fin`: remaining non-bare / non-`CloseWait`-dup peer-`<FIN>` `.Go` sub-cases. -/
structure PeerFinGoLeafResidual : Prop where
  /-- Leaf fields for `CloseWait` duplicate `<FIN>`, accepted or let through by the zero-window
  allowance (`rxVerd = .outsideWindow`, RFC 9293 section 3.10.7.4 first check), discharged through
  `peerFin_closeWait_dup_procRowOk`. The CE mark is honored only in window (`rxInWin`, RFC 3168
  section 6.1.5); `ecn_sync` on an advancing ACK, in and outside a SACK entry, is proved there for both
  verdicts from the fixed witnesses, `karn_sync` on an advancing ACK from the ACK stage's Karn
  marker (`arrive_ack_with_karn_kept` on CLOSE-WAIT), and `retrans_sync` and
  `retrans_timer_ge_lastSend` from the ACK stage (`same_ack_retrans_walk` on an ACK of nothing
  new); `cong_sync` in `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`. -/
  closeWait_dup_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .CloseWait → c.recv.fin = true →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      (rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow) →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs
  /-- Leaf fields for `Established → CloseWait` advancing-ACK bare in-order `<FIN>` (discharged
  through `peerFin_est_bare_adv_procRowOk`: 34 outer + 55/59 `RowMatchesInc` already proved;
  `ecn_sync`, in and outside a SACK entry, is proved there from the fixed witnesses, and
  `rto_sync` and `karn_sync` from the ACK stage's sample and Karn marker; `cong_sync` in
  `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`). -/
  est_bare_adv_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      arv.returnRoute = none →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed
  /-- Leaf field for `Established → CloseWait` non-advancing bare in-order `<FIN>` (covers BOTH
  `est_bare_same_ack` and `est_bare_old_ack`, discharged through `peerFin_est_bare_nonAdv_procRowOk`):
  the reaction step only; `Fld.cong_sync` is proved there (`peerFin_est_bare_nonAdv_cong_sync`). -/
  est_bare_nonAdv_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack → ¬ c.send.una.val < ack.val →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs := pinReaction c c2 c' ack sg c.now.val
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs
  /-- Leaf field for `FinWait2 → TimeWait` bare in-order `<FIN>`: the reaction step only
  (`peerFin_finWait2_procRowOk` proves the rest, `ecn_sync` included). -/
  finWait2_bare_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait2 → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack → ack.val ≤ c.send.max.val →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs : List (Entry Msg) :=
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs
  /-- Leaf fields for the bare in-order `<FIN>` on `FinWait1` past our SYN (`ISS < SND.UNA`),
  discharged through `peerFin_finWait1_procRowOk`: the reaction (`cong_sync` in
  `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`). -/
  finWait1_bare_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait1 → c.send.iss.val < c.send.una.val →
      c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs
  /-- Bare in-order `<FIN>` on `FinWait1` with our SYN unacknowledged (`SND.UNA = ISS`, a row left
  by a CLOSE in SYN-RECEIVED). Past our SYN the case is `finWait1_bare_leaf`. The reaction step
  and `ProcRowOk` are proved in `peerFinGoInputsResidual_of_leaf` (`peerFin_finWait1_procRowOk`):
  the reaction list is empty. -/
  finWait1_bare :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait1 → c.send.una = c.send.iss →
      c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed
  /-- Remaining non-bare / non-`CloseWait`-dup peer-`<FIN>` `.Go` sub-cases. The urgent
  report is the run's (`urgentReport c c' sg`); the reports it leaves (kept, or `UrgentSet`),
  both urgent clauses (`go_urgent_report_log`: the log after the receive is synchronized),
  the reactions at `now` of the pinned reaction list (`pin_facts`) and the decision's queue
  (`ReceiveQueueOk`, `TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue`) are proved in
  `peerFinGoInputsResidual_of_leaf`. -/
  other_fin :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
      ¬ ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
          c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ c.recv.next < c.recv.edge ∧
          rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
          sg.text = 0#usize ∧ seq.lift_seq c.recv.next sg.seq = ok c.recv.next ∧
          established inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
              (sampOf c sg.stamps ack tv))]) = true) →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
      let q : List UInt32 :=
        TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
        let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt optUrg optCong emitCwndRed ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc'

/-- **Drop-in discharge of `PeerFinGoInputsResidual`** from the minimal `PeerFinGoLeafResidual`. -/
theorem peerFinGoInputsResidual_of_leaf (leaf : PeerFinGoLeafResidual) :
    PeerFinGoInputsResidual where
  closeWait_dup := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hclk _ _ _ _ _ _ _ _ _ _ _ _
    -- Past the PAWS checks the segment is accepted or let through by the zero-window allowance.
    have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
      cases h0 : rxVerd c arv.segment with
      | accept => exact Or.inl rfl
      | outsideWindow => exact Or.inr rfl
      | rejectSendAck => exact (hv1 h0).elim
      | dropMissingTs => exact (hv2 h0).elim
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hcw]; trivial) hrec
    obtain ⟨hs0, hs1⟩ := leaf.closeWait_dup_leaf hrel hR hRows hNB hDue hslot hcw
      hrfin hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
      hsrc hret hverd hrst hsyn hack hfin hchecks hingress hact hgo hrun hlift hlo hhi htv
    -- `cong_sync`: the duplicate FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hcw]; intro h; cases h)
    obtain ⟨hcw', -, -, -, -, htk, -⟩ := peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0
      env offers hcw hrfin hseg hrst hsyn hack hfin hchecks.1 hchecks.2 hgo hrun
      (sampOf c sg.stamps ack tv)
    exact peerFin_closeWait_dup_procRowOk hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env
      offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hchecks hact
      hgo hrun hlift htv hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk (by rw [hcw']; trivial)⟩
  est_bare_adv := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hadv hack_le htv hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hs0 := leaf.est_bare_adv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun
      hlift hadv hack_le htv hready
    -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hest]; intro h; cases h)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
      peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom
        hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
        (sampOf c sg.stamps ack tv) hready
    have hft' : HasFourTuple c'.state := by
      revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
    -- `ReactionStep`: empty without a SACK entry, the entry's loss reaction with one
    have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    have hestL : established inc.agreed inc.proto = true := by
      have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
            [] (sampOf c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hret (arv.ce && ecnOn c) (sampOf c sg.stamps ack tv) none none []
    have hs1 := peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) hR hcs_nm
      hmatch0 hrec env hopen hiu hseg hsyn hack hgo hlift hadv hack_le htk hft' hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h => by rw [hfin_none] at h; cases h) htime hsmssCap
    exact peerFin_est_bare_adv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm
      hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc (fun h => by rw [hret] at h; cases h)
      hverd hrst hsyn hack hfin hurg
      htext0 hpos hchecks hact hgo hrun hlift hadv hack_le htv hready hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk hft'⟩
  est_bare_same_ack := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hsub := leaf.est_bare_nonAdv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun
      hlift (Nat.lt_irrefl _) hready
    exact peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm
      hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg
      htext0 hpos hchecks hact hgo hrun hlift (Nat.lt_irrefl _) hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
  bare_in_order_fw := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst3 hest_old hfresh hnoKept hroom
      hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret
      hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hlo hack_le htv
      hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rcases hst3 with hest | hfw1 | hfw2
    · have hnadv : ¬ c.send.una.val < ack.val := by have := hest_old hest; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
      rw [hs0] at hready
      rw [hs0, hr0]
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
      have hsub := leaf.est_bare_nonAdv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
        hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc
        hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo
        hrun hlift hnadv hready
      exact peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom
        hcs_nm hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
        hurg htext0 hpos hchecks hact hgo hrun hlift hnadv hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
    · by_cases hui : c.send.una = c.send.iss
      · have h0 := leaf.finWait1_bare hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept
          hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
          hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hlo
          hack_le htv hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        -- The arrival acknowledges our SYN (`peerFin_adv_of_syn_unacked`), and that ACK takes no
        -- SACK entry (`peerFin_fw1_iss_ack`): the reaction list is empty.
        have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hiss_max := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
        have hadv := peerFin_adv_of_syn_unacked hmatch0 env hft hiss_max hui hseg hack hgo hlift hready
        obtain ⟨-, -, -, hnf2, -, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hack_le hadv
        have hpr : pinReaction c c2 c' ack sg c.now.val = [] :=
          ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)).2.2
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        exact peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hroom hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hurg htext0 hpos hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
          ⟨Or.inr h0, by rw [hpr]; exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _,
            fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
      · have hiu : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
          omega
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        have hsub := leaf.finWait1_bare_leaf (s' := s') hrel hR hRows hNB hDue hslot hfw1
          hiu hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg
          hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks
          hingress hact hgo hrun hlift hlo hack_le htv hready
        -- past our SYN the procRowOk premise read at SND.UNA = ISS holds vacuously
        obtain ⟨h0, h1⟩ := hsub
        -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
        have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
          peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept
            hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
            (sampOf c sg.stamps ack tv) hready
        have hft' : HasFourTuple c'.state := by
          revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
        exact peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hroom hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hurg htext0 hpos hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
          ⟨h0, h1, fun _ => peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
            (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
            hseg hsyn hack hfin hgo hlift htk hft'⟩
    · obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
      have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hready0 : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true := by
        rwa [hs0] at hready
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw2]; trivial) hrec
      have hsub := leaf.finWait2_bare_leaf (s' := s') (tv := tv) hrel hR hRows hNB hDue hslot
        hfw2 hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc
        hnc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact
        hgo hrun hlift hack_le hready0
      exact peerFin_finWait2_procRowOk hrel hR hRows hNB hslot hfw2 hfresh hnoKept hroom hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg
        htext0 hpos hchecks hact hgo hrun hlift hack_le hready hclk_le hpr_off hsub
  other_fin := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hclk howed hstart hlen hkey hturn
      hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨hreact, hstep, hok⟩ :=
      leaf.other_fin hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
        hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
        hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hclk howed hstart hlen hkey
        hturn hrepo hadvo hdm hda hcnt hother hat
    -- The row has not taken the peer's FIN and takes text: ESTABLISHED (`est_recv_fin`),
    -- FIN-WAIT-1 (`RowReads.recv_fin_state`), FIN-WAIT-2 (`TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin`);
    -- CLOSE-WAIT has taken it (`RowReads.recv_fin_state`), which `hcw` excludes.
    have hpre : c.recv.fin = false ∧
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) := by
      cases hs : c.state with
      | Established => exact ⟨hRows.est_recv_fin at_ c hslot hs, Or.inl rfl⟩
      | FinWait1 => exact ⟨hrec.2.1.recv_fin_state.2 hs, Or.inr (Or.inl rfl)⟩
      | FinWait2 => exact ⟨TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hmatch0 hs, Or.inr (Or.inr rfl)⟩
      | CloseWait => exact (hcw ⟨hs, hrec.2.1.recv_fin_state.1 hs⟩).elim
      | _ => exact absurd hst (by rw [hs]; simp [IsOpenDataState])
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
    have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
    have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
    -- The processed row keeps a four-tuple: past the ACK check (`ack_go_facts`: the row stays
    -- ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2) the receive tail (`openTailOut`, with or without a
    -- FIN held beyond RCV.NXT) leaves the text stage's row in a state of `OpenTailState`, and
    -- the final row keeps that state.
    have hft0 := open_data_has_four_tuple hst
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
      -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
    have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft0)
    have hbytes := (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep).2.1
    obtain ⟨-, h2recv, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws)
      (runsLaw laws) env hgo
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; exact hpre.2
      · exact Or.inr (Or.inr e)
      · rcases hpre.2 with e' | e' | e' <;> rw [e'] at e <;> cases e
    have hverdG := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key env hrst hsyn hack
      ⟨hv1, hv2⟩ hact
    have hout := TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg hrst hsyn hack hverdG hpre.1 hbytes hgo
      hrun h2st'
    -- The decision's queue (`peerFin_other_queue`): no FIN kept, let through at a zero window,
    -- or a FIN kept beyond RCV.NXT, with the log's queue history (`queue_history_of_reads`).
    have hrq : ReceiveQueueOk inc.agreed inc.proto (openRx c c.now.val bts arv .process
        (arv.ce && ecnOn c)
        (TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)) :=
      TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue (c2 := c2) (c' := c') env hmatch0
        (TcpLayerTopCloseArrivePeerFinQueue.queue_history_of_reads hR hmatch0.in_names hcs_nm)
        hpre.1 hpre.2 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hfin hverdG
        hbytes hgo hrun h2st' rfl rfl rfl rfl rfl rfl
    have htkT : TcpLayerTopRowRecovery.TailKeep c2 c' :=
      (TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) env hgo h2st' hout).1
    have hfour' : HasFourTuple c'.state := by
      obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, -, h56, -, -, -, hfinal⟩ := hout
      have h5st : c5.state = c2.state := by
        obtain ⟨h5eq, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := _)
          (iM := _) (eR := _) (eM := _) (c2 := c2) (isAcc := rxInWin c arv.segment)
          (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
        rw [h5eq]
      have h6 : HasFourTuple c6.state := by
        rcases h56 with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
        · rw [e, h5st]
          rcases h2st' with e2 | e2 | e2 <;> rw [e2] <;> trivial
        all_goals rw [e]; trivial
      rcases hfinal with ⟨-, u, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact h6
    -- RCV.NXT of the processed row is below `seq.LIMIT` (`ProcRowOk.slot_wf`).
    have hbound : c'.recv.next.val < seq.LIMIT.val := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hne', -, -, hedge', -⟩ :=
        hok.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour'
      omega
    have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
      have hrw := (hRows.slot_wf at_ c hslot).1
      have := hrw.1
      have := hrw.2.1
      omega
    obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
      (bufLaw laws) (runsLaw laws) env hst hr' hchecks.1 hchecks.2 hsyn' hack' hgo hrun hbound
    obtain ⟨hnone, hsome, hrem⟩ := hreports hcap hpre.1 hpre.2
    -- The converse urgent clause, against the log (`go_urgent_report_log`): the run's report
    -- whenever the log after the receive is established and an urgent offset is past the
    -- octets received. The reactions are the pinned list's, each at `now` (`pin_facts`).
    have hnss : c.state ≠ .SynSent := by
      rcases hpre.2 with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
    have hsync0 : phase inc.agreed inc.proto = .synchronized := by
      rw [hmatch0.phase_eq]
      rcases hpre.2 with e | e | e <;> simp [rowPhase, e]
    have hph : phase inc.agreed inc.proto ≠ .synSent := by
      rw [hsync0]; intro h0; cases h0
    -- The log after the receive is synchronized (ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 before
    -- the receive; RFC 9293 3.10.7.4 processes URG in each, also before our SYN is acked).
    let xq : Rx := openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
      (TcpLayerTopDataRunsMem.boardSeqs
        (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)
    have hsyncA : phase inc.agreed (inc.proto ++ [.received xq]) = .synchronized :=
      TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized _ _ xq hsyn hsync0
    have hurgL := TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws)
      (c6 := c') (x := xq) hmatch0 (open_data_has_four_tuple hst) hnss hph hpre.1 hseg hsyncA rfl
      hrem
    exact ⟨_, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg, _, _, _, hrq,
      hurgL.1,
      hurgL.2,
      hreact,
      fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
        (t := c.now.val)).1 e he).1,
      hstep,
      fun h0 => ⟨congrArg conn.Reports.pending (hnone h0),
        by unfold rowPendingReports; rw [hnone h0]⟩,
      hsome, hfour', hok,
      peerFin_other_rtoEst (bts := bts) (m := m) (ceHon := arv.ce && ecnOn c)
        (optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (optCong := pinCong c c2 c' ack) (emitCwndRed := pinCwndRed c c2 ack sg)
        hR hRows hNB hslot hcs_nm hmatch0 hrec env hpre.2 hseg hsyn hack hfin hgo hlift hlo hhi htv
        htkT ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).1)⟩

/-- Drop-in `PeerFinGoPlusStep` from `PeerFinGoLeafResidual`. -/
theorem peerFinGoPlusStep_of_leaf (leaf : PeerFinGoLeafResidual) : PeerFinGoPlusStep :=
  peerFinGoPlusStep_of_inputsResidual (peerFinGoInputsResidual_of_leaf leaf)

/-- Drop-in quiet peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_quiet_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (leaf : PeerFinGoLeafResidual) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_quiet_plus now b relPlus selected openRow quiet (peerFinGoPlusStep_of_leaf leaf)

/-- Drop-in full peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (leaf : PeerFinGoLeafResidual)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_plus now b relPlus selected openRow (peerFinGoPlusStep_of_leaf leaf) onDue

end LeafResidual

#print axioms peerFin_slot_rows
#print axioms peerFin_send_max_le_buf_and_fin_wf
#print axioms peerFin_ack_stage_timers
#print axioms peerFin_closeWait_dup_timers
#print axioms peerFin_bare_in_order_timers
#print axioms peerFin_ts_sync
#print axioms peerFin_closeWait_dup_recv_fields
#print axioms peerFin_bare_recv_fields
#print axioms peerFin_send_buf_and_sent_before
#print axioms peerFin_rowMatchesInc
#print axioms peerFin_ts_sync_outside
#print axioms peerFin_procRowOk_of_match
#print axioms peerFin_nonAdv_advReactionOk
#print axioms peerFin_nonAdv_rto_last_karn_urgent
#print axioms peerFin_closeWait_dup_owed_sync
#print axioms peerFin_bare_owed_sync
#print axioms peerFin_finWait2_procRowOk
#print axioms peerFin_est_bare_adv_procRowOk
#print axioms peerFin_est_bare_nonAdv_procRowOk
#print axioms peerFin_closeWait_dup_procRowOk
#print axioms peerFin_iss_lt_max_of_ready
#print axioms peerFin_finWait1_bare_state_sync
#print axioms peerFin_finWait1_procRowOk
#print axioms peerFin_hpr_off
#print axioms peerFinGoInputsResidual_of_leaf
#print axioms peerFinGoPlusStep_of_leaf
#print axioms peerFin_arrival_quiet_plus_of_leaf
#print axioms peerFin_arrival_plus_of_leaf

end TcpLayerTopCloseArrivePeerFinResidual
