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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopDataGeneralGo: the ESTABLISHED accepted pre-FIN slice: the decision, the receive stage and the mask -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

/-! ## The `Go` tail of `arrive_open_general_with` -/

/-! ## The ESTABLISHED, accepted, pre-FIN slice: the decision and the text stage -/

section Slice

open TcpProtoSpec.SackRecovery

open TcpLayerTopDataProcText

open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopDataGeneralGoTextSpec

open TcpLayerSackInv (boardOf RunsInv)

open TcpLayerTopDataRunsMem (inBoard boardSeqs)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- What the steps of the `Go` tail before the text keep of a row that takes
text: the receiving side, the urgent bookkeeping the text stage reads, the
state up to the FIN-WAIT-1 to FIN-WAIT-2 move of an ACK covering our FIN (`AckMove`), the agreement, the generation, the ends, the clock, the reports, the
deferred bit, the negative advice owed, output owed (`owes`, which the ACK check may set but
never clears on a row that takes text), the reset owed, the
retransmission limits and the timestamp offset. -/
def StageKeep (c c' : conn.Conn B E) : Prop :=
  c'.recv = c.recv ∧
  c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
  c'.recv_cold.consumed = c.recv_cold.consumed ∧
  TcpLayerTopDataGeneralGoTakesText.AckMove c.state c'.state ∧ c'.agreed = c.agreed ∧
  c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧ c'.reports = c.reports ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
  (c.owes = true → c'.owes = true) ∧ c'.reset = c.reset ∧
  c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
  (c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.next_rtt_config = c.next_rtt_config) ∧
  c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
  c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧
  c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
  c'.congestion.repair = c.congestion.repair ∧ c'.congestion.mss = c.congestion.mss

theorem StageKeep.recv_buffer {c c' : conn.Conn B E} (keep : StageKeep c c') :
    c'.recv_buffer = c.recv_buffer := by
  unfold StageKeep at keep
  iterate 17 (replace keep := keep.2)
  exact keep.1

theorem StageKeep.repair {c c' : conn.Conn B E} (keep : StageKeep c c') :
    c'.congestion.repair = c.congestion.repair := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, repair, _⟩ := keep
  exact repair

/-- The steps before the text keep the SMSS. -/
theorem StageKeep.mss {c c' : conn.Conn B E} (keep : StageKeep c c') :
    c'.congestion.mss = c.congestion.mss := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mss⟩ := keep
  exact mss

/-- User settings read by the row's settings invariant. -/
def receiveSettings {B E : Type} (row : conn.Conn B E) :=
  (row.nagle, row.settings.algorithm, row.settings.r2_ms,
    row.user_timeout_ms, row.keep_alive_ms, row.settings.reports, row.tos, row.hop_limit, row.opened)

/-- On an ESTABLISHED row (`OpenEnv`), the ACK check answering `Go`, `heard`,
the Timestamps step of an acceptable segment and the ECN steps keep what
`StageKeep` lists. -/
theorem go_stage_rx_with_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (_hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn ∧ c5.state = c2.state := by
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin, _, _, _, _, _, _, _, _, _, repair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  have ackMss := (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec iR iM eR eM
    lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded hflight hgo).2.2
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin hrangeInside
  have hdef2 := inRangeFacts.deferred_mask
  have hrecv2 := inRangeFacts.recv_kept
  have hnow2 := inRangeFacts.clock_kept
  have hends2 := inRangeFacts.ends_kept
  have hagr2 := inRangeFacts.agreed_kept
  have h_opened2 := inRangeFacts.opened_kept
  have hreset2 := inRangeFacts.reset_kept
  have hgen2 := inRangeFacts.generation_kept
  have hrc2 := inRangeFacts.recv_cold_kept
  have hsettings2 := inRangeFacts.settings_kept
  have hr2_2 := inRangeFacts.r2_ms_kept
  have hr2s_2 := inRangeFacts.r2_syn_ms_kept
  have hadv2 := inRangeFacts.negative_advice_kept
  have htso2 := inRangeFacts.ts_bytes_offset_kept
  have hhas2 := inRangeFacts.has_rx_ack_window
  have hwindow2 := inRangeFacts.last_rx_ack_window
  have hfa := inRangeFacts.fin_transition
  have after := TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack) hest hfa
  have move := TcpLayerTopDataGeneralGoTakesText.AckMove.of_ackedState after.state
  have hfa' : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c2.state ∧
      c2.reports = c.reports ∧ (c.owes = true → c2.owes = true) :=
    ⟨move, after.reports, inRangeFacts.owes_kept
      (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closed (move.takesText hest))⟩
  have hst2 := hfa'.1
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2]
    rcases hst2.takesText hest with e | e | e <;> rw [e]
  -- `heard`.
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sack_len hgo
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.recv = c.recv ∧ c3.recv_cold = c.recv_cold ∧
      TcpLayerTopDataGeneralGoTakesText.AckMove c.state c3.state ∧
      c3.agreed = c.agreed ∧ c3.generation = c.generation ∧ c3.ends = c.ends ∧ c3.now = c.now ∧
      c3.reports = c.reports ∧
      (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c3.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧ (c.owes = true → c3.owes = true) ∧
      c3.reset = c.reset ∧ c3.settings = c.settings ∧ c3.settings.r2_ms = c.settings.r2_ms ∧
      (c3.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c3.next_rtt_config = c.next_rtt_config) ∧
      c3.send_cold.ts_offset = c.send_cold.ts_offset := by
    rw [hc3eq]
    exact ⟨hrecv2, hrc2, hst2, hagr2, hgen2, hends2, hnow2, hfa'.2.1, hdef2',
      hadv2, hfa'.2.2, hreset2, hsettings2, hr2_2, ⟨hr2s_2, inRangeFacts.next_rtt_config_kept⟩, htso2⟩
  have hk3 : StageKeep c c3 ∧ c3.has_rx_ack_window = true ∧ c3.last_rx_ack_window = sg.window ∧
      receiveSettings c3 = receiveSettings c ∧ c3.karn = c2.karn ∧ c3.state = c2.state := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h3
    refine ⟨⟨a1, by rw [a2], by rw [a2], a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, by rw [hc3eq]; exact storage.1, by rw [hc3eq]; exact storage.2, by rw [a2],
      by rw [hc3eq]; exact repair, by rw [hc3eq]; exact ackMss⟩,
      by rw [hc3eq]; exact hhas2, by rw [hc3eq]; exact hwindow2, ?_,
      by rw [hc3eq], by rw [hc3eq]⟩
    rw [hc3eq]
    change receiveSettings c2 = receiveSettings c
    unfold receiveSettings
    simp only [conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
      conn.Conn.tos, conn.Conn.hop_limit, hsettings2, h_opened2]
  -- The Timestamps step.
  have hk4 : StageKeep c c4 ∧ c4.has_rx_ack_window = true ∧ c4.last_rx_ack_window = sg.window ∧
      receiveSettings c4 = receiveSettings c ∧ c4.karn = c2.karn ∧ c4.state = c2.state := by
    cases hs : c3.agreed.stamps
    · rw [hc4b hs]; exact hk3
    · have hrun := hc4a hs
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val; rw [h3.1]; exact env.next_lim)
      rw [hrun] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact hk3
      | some q =>
        rcases q with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split
        · exact hk3
        · exact hk3
  -- The ECN steps.
  by_cases hce : ce = true ∧ c4.agreed.ecn = .On
  · obtain ⟨mask, hm, hmask, _⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
    rw [hc5a hce.1 hce.2] at hm
    obtain rfl := TcpLayerArrive.ok_inj hm
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, repair,
      mssKept⟩, hhas4, hwindow4, hsettings4, hkarn4⟩ := hk4
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by rw [← a10]; exact hmask, a11, a12, a13, a14,
      a15, a16, a17, a18, a19, a20, repair, mssKept⟩, hhas4, hwindow4, hsettings4, hkarn4⟩
  · have hoff : ce = true → c4.agreed.ecn = .Off := by
      intro hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hc, he⟩ hce
    rw [hc5b hoff]
    exact hk4

theorem go_stage_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.state = c2.state := by
  obtain ⟨hk, hseen, hwindow, hset, -, hst⟩ :=
    go_stage_rx_with_karn lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b
  exact ⟨hk, hseen, hwindow, hset, hst⟩

/-- `go_stage_rx_with_karn` for a segment the receive test did not accept but
the zero-window allowance let through (RFC 9293 section 3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"): the run skips
`note_timestamp` and the CE mark (`aogw_go_tail_shape` with `isAcc = false`),
so `c5` is `heard`'s row with only the CWR step on its ECN state. -/
theorem go_stage_rx_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc5 : c5 = { c3 with incarnation.ecn := tailEcn c3 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn ∧
      c5.agreed = c2.agreed ∧ c5.ecn = tailEcn c2 sg := by
  subst hc5
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have hagr : c3.agreed = c2.agreed := by rw [hc3eq]
  have hecn : c3.ecn = c2.ecn := by rw [hc3eq]
  have htail : tailEcn c3 sg = tailEcn c2 sg := by unfold tailEcn; rw [hagr, hecn]
  have hlast : (c3.agreed = c2.agreed) ∧ tailEcn c3 sg = tailEcn c2 sg := ⟨hagr, htail⟩
  cases hs : c3.agreed.stamps
  · obtain ⟨hk, h1, h2, h3, h4, -⟩ := go_stage_rx_with_karn lwB lwE env hest (ce := false)
      (c4 := c3) hgo hkf1 hc3 (fun h => by rw [hs] at h; cases h) (fun _ => rfl)
      (fun h => by cases h) (fun _ => rfl)
    exact ⟨hk, h1, h2, h3, h4, hlast⟩
  · -- The ACK check keeps the receive side (`arrive_ack_with_sync_total_spec`).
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
    have hrecv2 := (hin hrangeInside).recv_kept
    have hlim : c3.incarnation.recv.next.val < seq.LIMIT.val := by
      have hr : c3.recv = c.recv := by rw [hc3eq]; exact hrecv2
      change c3.recv.next.val < seq.LIMIT.val
      rw [hr]; exact env.next_lim
    obtain ⟨c4, hc4, hform⟩ :=
      TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
        (eM := eM) c3 sg hlim
    obtain ⟨hk, h1, h2, h3, h4, -⟩ := go_stage_rx_with_karn lwB lwE env hest (ce := false)
      (c4 := c4) hgo hkf1 hc3 (fun _ => hc4) (fun h => by rw [hs] at h; cases h)
      (fun h => by cases h) (fun _ => rfl)
    -- `note_timestamp` writes only TS.Recent and its time, which `StageKeep` does not read.
    have hc4' : c4 = c3 ∨ ∃ (v : U32) (t : U64), c4 =
        { c3 with incarnation.ts_recent := v, incarnation.recv_cold :=
            { c3.incarnation.recv_cold with ts_recent_at := t } } := by
      revert hform
      cases sg.stamps with
      | none => intro h; exact Or.inl h
      | some q =>
        rcases q with ⟨v, e⟩
        rintro ⟨pos, -, h⟩
        try dsimp only at h
        split at h
        · exact Or.inr ⟨v, c3.now, h⟩
        · exact Or.inl h
    rcases hc4' with rfl | ⟨v, t, rfl⟩
    · exact ⟨hk, h1, h2, h3, h4, hlast⟩
    · exact ⟨hk, h1, h2, h3, h4, hlast⟩

/-- An ACK check that answered `Go` on an open row saw SEG.ACK, lifted against
SND.UNA, in `[SND.UNA - MAX.SND.WND, SND.MAX]`. -/
theorem go_ack_in_range (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hl, hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1
  exact ⟨ack, hl, (TcpEffect.AckInside.of_out hout (fun h => by cases h)).window_range⟩

/-- `RcvSyncAt`, `RecvBufAt` and `RecvEarlyAt` read the receiving side,
the retained FIN marker and the urgent bookkeeping of the row. -/
theorem rx_clauses_congr (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {r1 r2 : conn.Conn B E} (hr : r1.recv = r2.recv)
    (hu : r1.recv_cold.urgent_signaled = r2.recv_cold.urgent_signaled)
    (hc : r1.recv_cold.consumed = r2.recv_cold.consumed)
    (fin : r1.recv_cold.early_fin = r2.recv_cold.early_fin)
    (buffer : r1.recv_buffer = r2.recv_buffer) (early : r1.early = r2.early)
    (a : Agreed) (p : List Event) (dl : Nat) :
    (RcvSyncAt lwE r1 a p ↔ RcvSyncAt lwE r2 a p) ∧
    (RecvBufAt lwB r1 a p dl ↔ RecvBufAt lwB r2 a p dl) ∧
    (RecvEarlyAt lwB lwE r1 a p ↔ RecvEarlyAt lwB lwE r2 a p) := by
  unfold RcvSyncAt RecvBufAt RecvEarlyAt ringByteAt keptPeerFin
  rw [hr, hu, hc, fin, buffer, early]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `RcvSyncAt` and `RecvEarlyAt` read of the receiving side only RCV.NXT,
the window's edge, the FIN flag and IRS, besides the retained FIN marker, the ring
and the run table: rows that differ in RCV.UP (or the reports, the cold mask,
the urgent bookkeeping) agree on both. -/
theorem rx_sync_early_congr (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {r1 r2 : conn.Conn B E} (hn : r1.recv.next = r2.recv.next) (he : r1.recv.edge = r2.recv.edge)
    (hf : r1.recv.fin = r2.recv.fin) (hi : r1.recv.irs = r2.recv.irs)
    (fin : r1.recv_cold.early_fin = r2.recv_cold.early_fin)
    (buffer : r1.recv_buffer = r2.recv_buffer) (early : r1.early = r2.early)
    (a : Agreed) (p : List Event) :
    (RcvSyncAt lwE r1 a p ↔ RcvSyncAt lwE r2 a p) ∧
    (RecvEarlyAt lwB lwE r1 a p ↔ RecvEarlyAt lwB lwE r2 a p) := by
  unfold RcvSyncAt RecvEarlyAt ringByteAt keptPeerFin
  rw [hn, he, hf, hi, fin, buffer, early]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A segment without text on a row with a retained FIN (`KeptFin`), URG set
or clear, at any SEG.SEQ in the window: the text stage takes nothing, runs
only its urgent step and keeps the retained FIN. -/
abbrev KeptFinEmpty (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  TcpLayerArrive.KeptFin c ∧ ¬ sg.text > 0#usize

/-- A segment with text on a row with a retained FIN (`KeptFin`), URG set or
clear, whose text does not reach RCV.NXT in order: it starts past RCV.NXT
(held below the FIN, RFC 9293 section 3.10.7.4 SHLD-31, or not held at all),
or all of it lies below RCV.NXT. RCV.NXT stays; eviction (RFC 2018 section 8)
may forget the FIN with its run. -/
abbrev KeptFinOffNext (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  TcpLayerArrive.KeptFin c ∧ sg.text > 0#usize ∧
    (c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)

/-- The receive geometry of an ESTABLISHED row whose receive tail keeps the
row ESTABLISHED: no retained FIN, or a retained FIN (`KeptFin`) and
in-order new text, URG set or clear, whose capped take stops before the FIN's
backing run (`CappedTextBeforeFinRun`), or a retained FIN and a segment
without text, URG set or clear (`KeptFinEmpty`), or a retained FIN and text
that does not reach RCV.NXT in order (`KeptFinOffNext`). -/
abbrev TailGeometry (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  (¬ TcpLayerArrive.KeptFin c) ∨
    (TcpLayerArrive.KeptFin c ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) ∨
    KeptFinEmpty c sg ∨ KeptFinOffNext c sg

/-- A row that keeps no FIN puts none in the decision's queue. -/
theorem keptPeerFin_toList_of_not_kept {c : conn.Conn B E} (h : ¬ TcpLayerArrive.KeptFin c) :
    (TcpLayerTopInv.keptPeerFin c).toList = [] := by
  rw [(TcpLayerTopInv.keptPeerFin_none_iff c).mpr (fun k => h ⟨k.2.1, k.2.2⟩)]
  rfl

/-- `U8.saturating_add` is the sum capped at `U8.max`. -/
theorem sat_add_u8_val (a b : U8) :
    (core.num.U8.saturating_add a b).val = min (a.val + b.val) U8.max := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U8 = U8.max := by scalar_tac
  rw [hmax]
  change min U8.max (a.val + b.val) % 2 ^ UScalarTy.U8.numBits = min (a.val + b.val) U8.max
  have hlt : min U8.max (a.val + b.val) < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

/-- A row whose kept-FIN slot is filled keeps a FIN (`KeptFin`). -/
theorem keptFin_of_isSome {c : conn.Conn B E} (h : (TcpLayerTopInv.keptPeerFin c).isSome = true) :
    TcpLayerArrive.KeptFin c := by
  by_contra absent
  rw [(TcpLayerTopInv.keptPeerFin_none_iff c).mpr (fun k => absent ⟨k.2.1, k.2.2⟩)] at h
  cases h

/-- A row before the peer's FIN that keeps a FIN fills its kept-FIN slot. -/
theorem isSome_of_keptFin {c : conn.Conn B E} (fresh : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c) : (TcpLayerTopInv.keptPeerFin c).isSome = true := by
  unfold TcpLayerTopInv.keptPeerFin
  split
  · rfl
  · next absent => exact absurd ⟨fresh, kept.1, kept.2⟩ absent

/-- A row that keeps no FIN reads no history: the `history` premise of the
`TailGeometry` slice lemmas, for any local configuration `cfg`. -/
theorem noKeptHistory (cfg : LocalConfig) {c : conn.Conn B E} (h : ¬ TcpLayerArrive.KeptFin c)
    {a : Agreed} {p : List Event} :
    TcpLayerArrive.KeptFin c → ValidTraceUntimed (fun _ : Unit => cfg) () exNet 0 a p :=
  fun k => absurd k h

/-- The text stage for `KeptFinEmpty`: `arrive_text` on the row `c5` the ACK
check and the ECN steps left (RCV.NXT and the state kept) runs only its urgent
step (`arrive_text_empty_open_spec`): the row is `c5` but for RCV.UP, the
reports, the cold receive state and the cold mask, with the retained FIN
marker and the deferred bit kept. -/
theorem kept_fin_empty_text (lwB : PoolProofs.Lawful iR iM)
    {c c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8)
    (ring5 : RingWf lwB c5.recv_buffer) (hrfin : c.recv.fin = false)
    (hempty : KeptFinEmpty c sg)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    (if ((sg.flags &&& arrive.URG) != 0#u8) = true then
      arrive.Conn.note_urgent iR iM eR eM c5 sg c5.recv.next else ok c5) = ok c6 ∧
    c6 = { c5 with
      incarnation.recv := { c5.recv with urgent := c6.recv.urgent }
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.cold_mask := c6.cold_mask } ∧
    c6.recv_cold.early_fin = c5.recv_cold.early_fin ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨-, empty⟩ := hempty
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; omega
  have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  obtain ⟨u, stage, run⟩ := TcpLayerTopDataProcText.arrive_text_empty_open_spec lwB c5 sg bytes
    h5st fresh5 hsyn0 hfin0 ring5 bounded5 empty
  rw [hc6] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨u', stage', shape, -, -, -, deferred, -⟩ :=
    TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
  obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans stage)
  refine ⟨stage, shape, ?_, deferred⟩
  split at stage
  · exact TcpLayerArrive.note_urgent_early_fin iR iM eR eM c5 _ sg _ stage
  · rw [← TcpLayerArrive.ok_inj stage]

/-- The ACK check answering `Go`, `heard`, the Timestamps step and the ECN
steps leave a sound cold mask (`ColdMaskSound`). -/
theorem go_stage_mask (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    ColdMaskSound c5 := by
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
  have h2mask := (hin hrangeInside).cold_mask_sound
  have h2recv : c2.recv = c.recv :=
    (hin hrangeInside).recv_kept
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3mask : ColdMaskSound c3 := by rw [hc3eq]; exact h2mask
  have h4mask : ColdMaskSound c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b hs]; exact h3mask
    · have hnext : c3.recv.next.val < seq.LIMIT.val := by
        rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg hnext
      rw [hc4a hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact h3mask
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact h3mask
  by_cases hce : ce = true ∧ c4.agreed.ecn = .On
  · obtain ⟨mask, hm5, _, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c4 with incarnation.ecn :=
        { tailEcn c4 sg with ece_owed := true } }
    rw [hc5a hce.1 hce.2] at hm5
    obtain rfl := TcpLayerArrive.ok_inj hm5
    exact hmask
  · have hoff : ce = true → c4.agreed.ecn = .Off := by
      intro hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hc, he⟩ hce
    rw [hc5b hoff]
    unfold tailEcn
    split
    · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h4mask
    · exact h4mask

/-- `go_stage_mask` for a segment the receive test did not accept (`go_stage_rx_untaken`): the
row after the ECN steps is `heard`'s with only the CWR step on its ECN state, and its cold mask
is sound. -/
theorem go_stage_mask_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc5 : c5 = { c3 with incarnation.ecn := tailEcn c3 sg }) :
    ColdMaskSound c5 := by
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
  have h2mask := (hin hrangeInside).cold_mask_sound
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3mask : ColdMaskSound c3 := by rw [hc3eq]; exact h2mask
  rw [hc5]
  unfold tailEcn
  split
  · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h3mask
  · exact h3mask

/-- `go_stage_rx_with_karn` with the stages as `aogw_go_tail` reads them for any verdict
`isAcc` of the receive test: acceptable, as there; not acceptable (the zero-window allowance),
`go_stage_rx_untaken`. -/
theorem go_stage_rx_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce isAcc : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn ∧ ColdMaskSound c5 ∧
      c5.state = c2.state := by
  cases hA : isAcc
  · have h43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
    subst h43
    have h5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
      hc5b (fun h => by rw [hA] at h; cases h)
    obtain ⟨k1, k2, k3, k4, k5, -, -⟩ := go_stage_rx_untaken lwB lwE env hest hgo hkf1 hc3 h5
    have k6 : c5.state = c2.state := by
      obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
      rw [hc3] at hc3'
      obtain rfl := TcpLayerArrive.ok_inj hc3'
      rw [h5, hc3eq]
    exact ⟨k1, k2, k3, k4, k5, go_stage_mask_untaken lwB lwE env hgo hc3 h5, k6⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := go_stage_rx_with_karn lwB lwE env hest hgo hkf1 hc3
      (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) (fun h => hc5b (fun _ => h))
    exact ⟨k1, k2, k3, k4, k5, go_stage_mask lwB lwE env hgo hc3 (hc4a hA)
      (fun hs => hc4b (fun _ => hs)) (hc5a hA) (fun h => hc5b (fun _ => h)), k6⟩

/-- The receive checks of an open row for a segment acceptable or let through by the zero-window
allowance (`AcceptOrZeroWindow`): no missing TSopt, the checks pass, and the receive test's
answer is `rxInWin`. -/
theorem go_checks_any {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {ce : Bool}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (env : OpenEnv deviceMtu lwB lwE c a p rs) {sg : arrive.Seg} {seg : Segment} (hseg : SegRel sg seg)
    (hsyn : seg.header.flags.syn = false)
    (hverd : AcceptOrZeroWindow c seg ce) :
    ChecksPass iR iM eR eM c sg ∧
      (∀ L W isAcc, arrive.segment_length sg = ok L →
        conn.Conn.receive_window iR iM eR eM c = ok W →
        arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c seg) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hrej : rxPawsRej c seg = false := acceptOrZeroWindow_checks hverd
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hAcc : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c seg := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
  refine ⟨⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩, hAcc⟩
  rcases hverd with h0 | ⟨-, -, hw0, hseq⟩
  · left
    rw [hAcc L W isAcc hL hW hacc]
    exact rxInWin_of_accept h0
  · right
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩

/-- The Timestamps step as `aogw_go_tail_any` reads it: skipped (`c4 = c3`), or run on an
acceptable segment with Timestamps on. -/
theorem stage_ts_any {c3 c4 : conn.Conn B E} {sg : arrive.Seg} {isAcc : Bool}
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) :
    c4 = c3 ∨ (c3.agreed.stamps = .On ∧ isAcc = true ∧
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) := by
  cases hs : c3.agreed.stamps
  · exact Or.inl (hc4b (fun _ => hs))
  · cases hI : isAcc
    · exact Or.inl (hc4b (fun h => by rw [hI] at h; cases h))
    · exact Or.inr ⟨rfl, rfl, hc4a hI hs⟩

/-- The CE step as `aogw_go_tail_any` reads it: the CE mark taken (acceptable, CE, ECN on), or
only the CWR step on the ECN state. -/
theorem stage_ecn_any {c4 c5 : conn.Conn B E} {sg : arrive.Seg} {isAcc ce : Bool}
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    (isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∨
    ((isAcc = true → ce = true → c4.agreed.ecn = .Off) ∧
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) := by
  by_cases h : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
  · exact Or.inl ⟨h.1, h.2.1, h.2.2, hc5a h.1 h.2.1 h.2.2⟩
  · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
      intro hA hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hA, hc, he⟩ h
    exact Or.inr ⟨hoff, hc5b hoff⟩

end Slice

end TcpLayerTopDataGeneralGo
