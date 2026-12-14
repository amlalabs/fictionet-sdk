import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.PendingFin
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Idle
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
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Seq.Constants

/-! # The receive tail after the ACK check, whatever SEG.ACK (`TcpLayerTopDataGeneralGoAdvTail`)

`go_tail_keep`: on an ESTABLISHED row that `arrive_ack_with` answered `Go`
with the row `c2`, an accepted segment without RST, SYN or FIN on an open
receive side, the rest of `arrive_open_general_with`
(`heard`, `note_timestamp`, the ECN steps, `arrive_text` and the final
`owes`) leaves the row `c'` with the timers, the send side, the RTT state, the
retransmission bookkeeping, the outstanding time, the reopen state and the
idle settings of `c2`, the wake time exact or the timers of `c2`; with idle
off the idle timer, its deadlines and the keep-alive state of `c2`, with idle
on the idle-timer clauses after `heard` (`heard_on_clauses`).

This is the part of `TcpLayerTopDataGeneralGo.go_slice_keep` after the ACK
check, read from the same translated steps, and stated for any `c2`: the
advancing-ACK slice reads it after `advance_una_inner`, the same-ACK slice
after the duplicate or no-op stage.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoHost (ackView)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopCloseArriveTextSpec (CappedTextBeforeFinRun)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvTail

/-- Settings and row identity preserved by an established receive. -/
structure OpenTailSettingsFrame {B E : Type} (c row : conn.Conn B E) : Prop where
  agreed : row.agreed = c.agreed
  generation : row.generation = c.generation
  ends : row.ends = c.ends
  reset : row.reset = c.reset
  settings : row.settings = c.settings
  syn_retry_limit : row.retrans.r2_syn_ms = c.retrans.r2_syn_ms
  timestamp_offset : row.send_cold.ts_offset = c.send_cold.ts_offset
  user_settings : receiveSettings row = receiveSettings c
  repair : row.congestion.repair = c.congestion.repair
  mss : row.congestion.mss = c.congestion.mss
  invalid_ack_at : row.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at

private structure OpenTailSettingsBase {B E : Type} (c row : conn.Conn B E) : Prop where
  agreed : row.agreed = c.agreed
  generation : row.generation = c.generation
  ends : row.ends = c.ends
  reset : row.reset = c.reset
  settings : row.settings = c.settings
  syn_retry_limit : row.retrans.r2_syn_ms = c.retrans.r2_syn_ms
  timestamp_offset : row.send_cold.ts_offset = c.send_cold.ts_offset
  user_settings : receiveSettings row = receiveSettings c
  repair : row.congestion.repair = c.congestion.repair
  mss : row.congestion.mss = c.congestion.mss

/-- The receive tail after `arrive_ack_with` answered `Go` with `c2`.
The retained FIN case takes in-order text whose cap stops before the
backing run. -/
theorem go_tail_keep {B E : Type}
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
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.timers.retransmit = c2.timers.retransmit ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = c2.timers.time_wait ∧
    (c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∨
     c'.timers = c2.timers) ∧
    c'.send = c2.send ∧ c'.now = c2.now ∧ c'.state = c2.state ∧
    c'.rtt = c2.rtt ∧ c'.rtt_config = c2.rtt_config ∧ c'.retrans = c2.retrans ∧
    c'.outstanding_since = c2.outstanding_since ∧ c'.reopen = c2.reopen ∧
    c'.idle = c2.idle ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
    c'.user_timeout_ms = c2.user_timeout_ms ∧ c'.agreed = c2.agreed ∧
    c'.send_cold = c2.send_cold ∧
    ackView c' = ackView c2 ∧ c'.karn = c2.karn ∧
    TcpLayerTopDataGeneralGoTakesText.AckMove c.state c2.state ∧
    OpenTailSettingsFrame c c' ∧
    (c2.idle = .Off → c'.timers.idle = c2.timers.idle ∧ c'.keep_alive_at = c2.keep_alive_at ∧
      c'.user_timeout_at = c2.user_timeout_at ∧ c'.keep_alive_owed = c2.keep_alive_owed ∧
      c'.keep_alive_from = c2.keep_alive_from ∧ c'.last_heard = c2.last_heard) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c2.now ∧ c'.last_heard = c2.now ∧
      IdleClauses c') ∧
    c'.has_rx_ack_window = c2.has_rx_ack_window ∧ c'.last_rx_ack_window = c2.last_rx_ack_window := by
  let sender := fun row : conn.Conn B E =>
    (ackView row, row.karn, row.has_rx_ack_window, row.last_rx_ack_window)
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
  obtain ⟨hkeep, -, -, userSettings, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, agreement, generation, ends, -, -, -, -, _, reset, settings, _,
    ⟨synRetry, -⟩, timestampOffset, stageRing, stageRuns, stageFin, repairMode, mssMode⟩ := hkeep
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
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3rt, -, h3tw, h3per, h3wake⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.rtt_config = c2.rtt_config ∧ c3.send = c2.send ∧ c3.now = c2.now ∧
      c3.rtt = c2.rtt ∧ c3.reopen = c2.reopen ∧ c3.retrans = c2.retrans ∧
      c3.outstanding_since = c2.outstanding_since ∧ c3.idle = c2.idle ∧
      c3.keep_alive_ms = c2.keep_alive_ms ∧ c3.user_timeout_ms = c2.user_timeout_ms ∧
      c3.agreed = c2.agreed ∧ c3.send_cold = c2.send_cold := by
    rw [hc3eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have senderHeard : sender c3 = sender c2 := by
    dsimp only [sender, ackView]
    rw [h3tw, h3per, hc3eq]
  have h3state : c3.state = c2.state := by rw [hc3eq]
  have h3mask : ColdMaskSound c3 := by
    rw [hc3eq]
    exact h2mask
  -- `note_timestamp`.
  have h43 : c4.rtt_config = c3.rtt_config ∧ c4.timers = c3.timers ∧ c4.agreed = c3.agreed ∧
      IdleView c3 c4 ∧ ColdMaskSound c4 ∧ sender c4 = sender c3 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h3mask, rfl⟩
    · have hnext : c3.recv.next.val < seq.LIMIT.val := by
        rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg hnext
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none =>
        intro hform; rw [hform]
        exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h3mask, rfl⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h3mask, rfl⟩
  -- The ECN steps.
  have h54 : c5.rtt_config = c4.rtt_config ∧ c5.timers = c4.timers ∧ c5.agreed = c4.agreed ∧
      IdleView c4 c5 ∧ ColdMaskSound c5 ∧ sender c5 = sender c4 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, _, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn :={ tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hmask, ?_⟩
      dsimp only [sender, ackView]
      unfold tailEcn
      split <;> rfl
    · rw [h54e]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · unfold tailEcn
        split
        · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h43.2.2.2.2.1
        · exact h43.2.2.2.2.1
      · dsimp only [sender, ackView]
        unfold tailEcn
        split <;> rfl
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by clear h3wake; omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0' := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  have keptIff : TcpLayerArrive.KeptFin c5 ↔ TcpLayerArrive.KeptFin c := by
    change (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val) ↔
      (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    rw [h5recv, stageFin]
  have textFrame : c6.state = c5.state ∧ c6.rtt_config = c5.rtt_config ∧
      c6.agreed = c5.agreed ∧ IdleView c5 c6 ∧ sender c6 = sender c5 ∧
      OpenTailSettingsBase c c6 ∧
      c6.timers.persist = c5.timers.persist ∧
      c6.timers.time_wait = c5.timers.time_wait ∧
      (c6.timers.wake.val = min c6.timers.retransmit.val
        (min c6.timers.ack.val (min c6.timers.time_wait.val
          (min c6.timers.persist.val c6.timers.idle.val))) ∨ c6.timers = c5.timers) := by
    rcases hfin0' with hfin0 | ⟨hu, hk, ht⟩ | ⟨hu, hk, ht, hoff⟩
    rotate_left
    · -- a FIN the run leaves untaken (`go_text_stage_fin_untaken`)
      obtain ⟨shape, -, -, -, -, -, -, rt, tw, per, idle, wake, -⟩ :=
        TcpLayerTopDataGeneralGo.go_text_stage_fin_untaken lwB lwE hm hest h5recv
          (h5st.takesText hest) stageRing stageRuns stageFin h54.2.2.2.2.1 hwf hruns hroom hle hedge
          hrfin hsyn0 hbytes hk ht hc6 hu
      rw [shape]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, idle, rt, rfl, rfl, rfl, rfl⟩, ?_,
        ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩, per, tw, wake⟩
      dsimp only [sender, ackView]
      rw [per, tw]
    · -- a FIN the run leaves untaken on a row keeping one (`go_text_stage_kept_fin_untaken`)
      obtain ⟨shape, -, -, -, -, -, -, rt, tw, per, idle, wake, -⟩ :=
        TcpLayerTopDataGeneralGo.go_text_stage_kept_fin_untaken lwB lwE hm hest h5recv
          (h5st.takesText hest) stageRing stageRuns stageFin h54.2.2.2.2.1 hwf hruns hroom hle hedge
          hrfin hsyn0 hbytes hk ht hoff hc6 hu
      rw [shape]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, idle, rt, rfl, rfl, rfl, rfl⟩, ?_,
        ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩, per, tw, wake⟩
      dsimp only [sender, ackView]
      rw [per, tw]
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, lifted, textLifted,
      inOrder, hasText, cap⟩ | third | fourth
    · obtain ⟨actual, run, post⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
        (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes (fun h => hnoKept (keptIff.mp h))
      rw [hc6] at run
      obtain rfl := TcpLayerArrive.ok_inj run
      dsimp only [ArriveTextOpenPost] at post
      obtain ⟨shape, -, -, -, -, -, -, take⟩ := post
      have rt := take.retransmit
      have tw := take.time_wait
      have per := take.persist
      have idle := take.idle
      have wake := take.wake
      rw [shape]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, idle, rt, rfl, rfl, rfl, rfl⟩, ?_,
        ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩, per, tw, wake⟩
      dsimp only [sender, ackView]
      rw [per, tw]
    · have stops : CappedTextBeforeFinRun iR iM eR eM lwB lwE c5 sg textPosition := by
        unfold CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      obtain ⟨u, -, ushape, -, -, -, -, -, -, -, -, -, timers, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (h5st.takesText hest) h54.2.2.2.2.1 (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing, hmin]; exact hruns)
          (by rw [h5recv]; exact hrfin) (keptIff.mpr kept) (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
      obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, u = { c5 with
          incarnation.cold_mask := cm, incarnation.recv := { c5.recv with urgent := up },
          reports := reps, incarnation.recv_cold := rc } := ⟨_, _, _, _, ushape⟩
      rw [timers.shape]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, timers.idle, timers.retransmit, rfl, rfl, rfl, rfl⟩,
        ?_, ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩,
        timers.persist, timers.time_wait, timers.wake⟩
      dsimp only [sender, ackView]
      rw [timers.persist, timers.time_wait]
    · obtain ⟨-, shape, -, -⟩ := TcpLayerTopDataGeneralGo.kept_fin_empty_text lwB h5recv
        (h5st.takesText hest) hle hedge hsyn0 hfin0 (by rw [stageRing]; exact hwf) hrfin third hc6
      obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, c6 = { c5 with
          incarnation.recv := { c5.recv with urgent := up }
          reports := reps
          incarnation.recv_cold := rc
          incarnation.cold_mask := cm } := ⟨_, _, _, _, shape⟩
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩,
        rfl, rfl, Or.inr rfl⟩
    · -- A retained FIN and text off RCV.NXT: the frame of `arrive_text_open_bytes_marker`.
      obtain ⟨-, -, off⟩ := fourth
      obtain ⟨actual, run, post, -, -⟩ := TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE
        c5 sg bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes (Or.inr (by rw [h5recv]; exact off))
      rw [hc6] at run
      obtain rfl := TcpLayerArrive.ok_inj run
      dsimp only [ArriveTextOpenPost] at post
      obtain ⟨shape, -, -, -, -, -, -, take⟩ := post
      have rt := take.retransmit
      have tw := take.time_wait
      have per := take.persist
      have idle := take.idle
      have wake := take.wake
      rw [shape]
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, idle, rt, rfl, rfl, rfl, rfl⟩, ?_,
        ⟨agreement, generation, ends, reset, settings, synRetry, timestampOffset, userSettings, repairMode, mssMode⟩, per, tw, wake⟩
      dsimp only [sender, ackView]
      rw [per, tw]
  obtain ⟨h6st, e6cfg, e6agreed, v56, senderText, rowSettings, h6per, h6tw, h6wake⟩ := textFrame
  have hia6 : c6.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
    have h2ia : c2.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at :=
      congrArg (fun rc => rc.invalid_ack_at) (hin hrangeInside).recv_cold_kept
    have h3ia : c3.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at :=
      (TcpEffect.heard_invalid_ack_at iR iM eR eM hc3).1
    have h4ia : c4.incarnation.recv_cold.invalid_ack_at = c3.incarnation.recv_cold.invalid_ack_at := by
      rcases stage_ts_any hc4a hc4b with h43e | ⟨_, _, hc4n⟩
      · rw [h43e]
      · exact (TcpEffect.note_timestamp_invalid_ack_at iR iM eR eM hc4n).1
    have h5ia : c5.incarnation.recv_cold.invalid_ack_at = c4.incarnation.recv_cold.invalid_ack_at := by
      rcases stage_ecn_any hc5a hc5b with ⟨_, _, _, hc5r⟩ | ⟨_, h54e⟩
      · obtain ⟨_, hm5, _, _⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
        rw [hc5r] at hm5
        obtain rfl := TcpLayerArrive.ok_inj hm5
        rfl
      · rw [h54e]
    have hns5 : c5.incarnation.state ≠ .SynReceived := by
      change c5.state ≠ .SynReceived
      rcases h5st.takesText hest with e | e | e <;> intro h <;> rw [e] at h <;> cases h
    exact (TcpEffect.arrive_text_invalid_ack_at iR iM eR eM hns5 hc6).trans
      (h5ia.trans (h4ia.trans (h3ia.trans h2ia)))
  obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by rcases (h5st.trans_eq h6st).takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
  have v : IdleView c3 { c6 with incarnation.ack_owed := ao, owes := ow } :=
    ((h43.2.2.2.1.trans h54.2.2.2.1).trans v56).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  have senderFinal : sender { c6 with incarnation.ack_owed := ao, owes := ow } = sender c2 :=
    senderText.trans (h54.2.2.2.2.2.trans (h43.2.2.2.2.2.trans senderHeard))
  obtain ⟨view, retained⟩ := Prod.mk.inj senderFinal
  obtain ⟨karn, retainedWindow⟩ := Prod.mk.inj retained
  obtain ⟨hasAckWindow, lastAckWindow⟩ := Prod.mk.inj retainedWindow
  have stateFinal : c6.state = c2.state := v.state.trans h3state
  have stateAfterAck : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c2.state :=
    h5st.trans_eq (stateFinal.symm.trans h6st)
  obtain ⟨g_cfg, g_send, g_now, g_rtt, g_reopen, g_retrans, g_os, g_idle, g_kam, g_utm, g_agreed,
    g_cold⟩ := h3
  refine ⟨v.retransmit.trans h3rt, ?_, ?_, ?_, v.send.trans g_send, v.now.trans g_now, stateFinal,
    v.rtt.trans g_rtt, ?_, v.retrans.trans g_retrans, v.outstanding_since.trans g_os,
    v.reopen.trans g_reopen, v.idle.trans g_idle, v.keep_alive_ms.trans g_kam,
    v.user_timeout_ms.trans g_utm, ?_, v.send_cold.trans g_cold, view, karn, stateAfterAck,
    ⟨rowSettings.agreed, rowSettings.generation, rowSettings.ends, rowSettings.reset,
      rowSettings.settings, rowSettings.syn_retry_limit, rowSettings.timestamp_offset,
      rowSettings.user_settings, rowSettings.repair, rowSettings.mss, hia6⟩, fun hoff => ?_,
    (fun hon hka hut hnb hiss hos => ?_), hasAckWindow, lastAckWindow⟩
  · show c6.timers.persist = _
    rw [h6per, h54.2.1, h43.2.1]
    exact h3per
  · show c6.timers.time_wait = _
    rw [h6tw, h54.2.1, h43.2.1]
    exact h3tw
  · show (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val)))) ∨ c6.timers = c2.timers
    rcases h6wake with h | h
    · exact Or.inl h
    have e : c6.timers = c3.timers := h.trans (h54.2.1.trans h43.2.1)
    rw [e]
    rcases h3wake with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  · show c6.rtt_config = _
    rw [e6cfg, h54.1, h43.1, g_cfg]
  · show c6.agreed = _
    rw [e6agreed, h54.2.2.1, h43.2.2.1, g_agreed]
  · have hc32 : c3 = { c2 with incarnation.last_keep_alive := seq.FAR } := by
      have h := hc3
      rw [TcpLayerHeard.heard_off_eq _ _ _ _ _ _ hoff] at h
      exact (TcpLayerArrive.ok_inj h).symm
    rw [hc32] at v
    exact ⟨v.idle_timer, v.keep_alive_at, v.user_timeout_at, v.keep_alive_owed,
      v.keep_alive_from, v.last_heard⟩
  · obtain ⟨k1, k2, k3, hcl⟩ := heard_on_clauses (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (c2 := c2) (c3 := c3) hka hut hon hnb hiss hos hc3
    have hki63 : ({ c6 with incarnation.ack_owed := ao, owes := ow } : conn.Conn B E).settings.keep_alive_intvl_ms =
        c3.settings.keep_alive_intvl_ms := by
      show c6.settings.keep_alive_intvl_ms = c3.settings.keep_alive_intvl_ms
      rw [rowSettings.settings, ← (hin hrangeInside).settings_kept, hc3eq]
    exact ⟨v.keep_alive_owed.trans k1, v.keep_alive_from.trans k2, v.last_heard.trans k3,
      hcl.congr v hki63⟩

/-- A normal ACK and its receive tail keep the release recorded before the arrival. -/
theorem orphan_release_after_open_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 final : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (four : HasFourTuple c.state)
    (run : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (tail : ackView final = ackView c2) (log : entries inc'.log = entries inc.log ++ es) :
    final.orphaned = c.orphaned ∧
      TcpLayerTopFrame.Fld.orphan_release.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' final inc' := by
  obtain ⟨ownerAck, settingsAck, finAck⟩ := TcpLayerTopOpenGoRowRecords.ack_go_release_frame env run
  simp only [ackView, Prod.mk.injEq] at tail
  obtain ⟨_, send, _, _, _, _, _, _, _, _, _, _, _, _, _, ownerTail, settingTail⟩ := tail
  have notTw : c.state ≠ .TimeWait := by
    rcases env.state with state | state | state | state | state | state <;>
      rw [state] <;> exact conn.State.noConfusion
  have fin : final.send.fin = c.send.fin := by rw [send, finAck]
  have setting := settingTail.trans (congrArg conn.Settings.fin_timeout_ms settingsAck)
  have owner := ownerTail.trans ownerAck
  refine ⟨owner, ?_⟩
  intro _ _ hasFin released
  rw [log]
  exact (matched.orphan_release four notTw (fin ▸ hasFin) (owner ▸ released)).append
    setting

#print axioms go_tail_keep

end TcpLayerTopDataGeneralGoAdvTail
