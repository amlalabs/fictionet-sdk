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
import TcpLayer.Lemmas.Timers.WindowTaken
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
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

section SliceTsSync
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # TcpLayerTopDataGeneralGo: the slice keeps the idle clauses: go_slice_keep and the timers -/

/-- What the slice's run keeps of the row when SEG.ACK = SND.UNA, for the
timer clauses of `ProcRowOk`: the RTT configuration, SND.UNA and SND.NXT
(the ACK acknowledges nothing new), the clock and the state, and the
persist timer as `arrive_ack_with` moves it (`PersistAcked`, RFC 9293 section 3.8.6.1; `heard`, `note_timestamp`, the ECN steps, `arrive_text` and
the final `owes` keep it), the TIME-WAIT timer and its far flag as they were,
and the wake time exact or the timers as they were. Also the send side
`arrive_ack_with` left (ISS, SND.MAX, the send buffer and the FIN as they
were), the RTT and reopen state, the retransmission timer kept or armed by
`handle_ece`, the times `zwp_acked` may set, and the idle settings; with idle
off the idle timer, its deadlines and the keep-alive state as they were, with
idle on the idle-timer clauses after `heard` (`heard_on_clauses`). The old
row's keep-alive and user-timeout bounds, idle setting and outstanding time
are premises. -/
theorem go_slice_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨
      (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔
      (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hos : c.retrans.retry_since.val ≤ c.now.val) :
    c'.rtt_config = c.rtt_config ∧
    PersistAcked c c' ∧
    c'.send.una = c.send.una ∧ c'.send.next.val ≤ max c.send.next.val c.send.max.val ∧
    c'.now = c.now ∧ c'.state = c.state ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    (c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∨
     c'.timers = c.timers) ∧
    -- the send side as `arrive_ack_with` left it, and with SEG.ACK at or below SND.UNA
    -- its fields the row bounds read as they were
    c'.send = c2.send ∧ c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
    c'.send_buffer = c.send_buffer ∧ c'.send.fin = c.send.fin ∧
    -- the RTT state and the reopen state kept; the retransmission timer kept or armed
    -- at now + RTO by `handle_ece`; SND.UNA's and the outstanding time kept or set to
    -- now and the probe time kept or cleared by `zwp_acked`
    c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
    (c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
    ((c'.timers.retransmit = c.timers.retransmit ∨
       c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
      (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
    (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
    (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (c'.retrans.retry_since = c.retrans.retry_since ∨ c'.retrans.retry_since = c.now) ∧
    -- the idle settings kept; idle off: the idle timer, its deadlines and the keep-alive
    -- state as they were; idle on: `heard` clears the keep-alive debt, sets the
    -- keep-alive and last-heard times to now and re-arms the idle timer
    c'.idle = c.idle ∧ c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
      c'.user_timeout_at = c.user_timeout_at ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
      c'.keep_alive_from = c.keep_alive_from ∧ c'.last_heard = c.last_heard) ∧
    (c.idle = .On → c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧
      c'.last_heard = c.now ∧ IdleClauses c') ∧ c'.agreed = c.agreed := by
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
  obtain ⟨hkeep, -, -, -, -, stageMask, h52⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, h5agreed, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpersist, -, htwk, hwin2, -, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  -- SEG.ACK lifts to SND.UNA or below it, and in range, since the ACK check went on.
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; rewrite [seq.CYCLE_eq] at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this; omega
  have hackle : ack.val ≤ c.send.una.val := lift_le_una_of_not_lt32 hseg.ack hnoadv hU hU2 hlift
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have h2rtt := inRangeFacts.rtt_config_kept
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  have h2next := inRangeFacts.next_after
  have h2recv := inRangeFacts.recv_kept
  have h2now := inRangeFacts.clock_kept
  have h2idle := inRangeFacts.idle_kept
  have h2kam := inRangeFacts.keep_alive_ms_kept
  have h2utm := inRangeFacts.user_timeout_ms_kept
  have h2lh := inRangeFacts.last_heard_kept
  have h2kaf := inRangeFacts.keep_alive_from_kept
  have h2fa := inRangeFacts.fin_transition
  have hnlt : ¬ c.send.una.val < ack.val := by omega
  have h2una' : c2.send.una = c.send.una := by rw [h2una]; simp [hnlt]
  have h2next' : c2.send.next.val ≤ max c.send.next.val c.send.max.val := h2max ▸ h2next.within
  have hne2 : c.state ≠ .Closing := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest
  have hne3 : c.state ≠ .LastAck := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_lastAck hest
  have h2st : c2.state = c.state := by
    obtain ⟨hF, hT⟩ := h2fa
    exact bool_cases (fun h => (hF h).2.1)
      (fun h => ((hT h).2.2.2 (hkf1.not_finWait1 hlift hnlt h) hne2 hne3).2.1)
  have h2fk : c2.send.fin = c.send.fin ∧ c2.keep_alive_owed = c.keep_alive_owed :=
    have after := TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack) hest h2fa
    ⟨after.fin, after.keep_alive_owed⟩
  have h2buf : c2.send_buffer = c.send_buffer := (hwin2 hrangeInside).2.2.2 hnlt
  obtain ⟨s_rtt, s_ro, s_urg, s_rt, s_us, s_ps, s_os, s_off, -⟩ :=
    (TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env hest hgo hkf1 hlift hnlt).1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3rt, -, h3tw, h3per, h3wake⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.rtt_config = c.rtt_config ∧ c3.send = c2.send ∧ c3.now = c.now ∧
      c3.recv = c.recv := by
    rw [hc3eq]; exact ⟨h2rtt, rfl, h2now, h2recv⟩
  have v3 : c3.rtt = c2.rtt ∧ c3.reopen = c2.reopen ∧ c3.retrans = c2.retrans ∧
      c3.retrans.retry_since = c2.retrans.retry_since ∧ c3.idle = c2.idle ∧
      c3.keep_alive_ms = c2.keep_alive_ms ∧ c3.user_timeout_ms = c2.user_timeout_ms := by
    rw [hc3eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3_cold : c3.send_cold = c2.send_cold := by rw [hc3eq]
  -- `note_timestamp`.
  have h43 : c4.rtt_config = c3.rtt_config ∧ c4.timers = c3.timers ∧ c4.send = c3.send ∧
      c4.now = c3.now ∧ (c4.incarnation.tw_at_far = c3.incarnation.tw_at_far ∧
        c4.send_buffer = c3.send_buffer) ∧ IdleView c3 c4 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val
                               rw [h3.2.2.2]; exact env.next_lim)
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  -- The ECN steps.
  have h54 : c5.rtt_config = c4.rtt_config ∧ c5.timers = c4.timers ∧ c5.send = c4.send ∧
      (c5.incarnation.tw_at_far = c4.incarnation.tw_at_far ∧ c5.send_buffer = c4.send_buffer) ∧
      IdleView c4 c5 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [h54e]
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
  have hfin0 := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  obtain ⟨heq, -, -, -, -, -, -, h6rt, h6tw, h6per, h6idl, h6wake, -, -⟩ :=
    go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin stageMask hwf hruns hroom
      hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have v56 : IdleView c5 c6 := by
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      h6idl, h6rt, rfl, rfl, rfl, rfl⟩
  have hcl6 : c6.state ≠ .Closed := by
    rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  obtain ⟨ao, at_, ow, rfl⟩ := go_tail_any_row htail htailZ hcl6
  have e6 : c6.rtt_config = c5.rtt_config ∧ c6.send = c5.send ∧ c6.now = c5.now := by
    rw [heq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨timer2, h2wake⟩ := htwk hne2 hne3
  obtain ⟨h2tw, h2twf⟩ :=
    timer2 (by
      by_cases waiting : c.state = .FinWait1
      · exact Or.inr (Or.inl (by rw [h2st, waiting]; exact conn.State.noConfusion))
      · exact Or.inl waiting)
  refine ⟨?_, ?_, ?_, ?_, ?_, (by show c6.state = c.state; rw [heq]; exact h52.trans h2st), ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · have v : IdleView c3 { c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } :=
      ((h43.2.2.2.2.2.trans h54.2.2.2.2).trans v56).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨v3rtt, v3ro, v3ret, v3os, v3id, v3kam, v3utm⟩ := v3
    have vs : ({ c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } : conn.Conn B E).send = c2.send := v.send.trans h3.2.1
    have buffer : c6.send_buffer = c.send_buffer := by
      rw [heq]
      change c5.send_buffer = c.send_buffer
      rw [h54.2.2.2.1.2, h43.2.2.2.2.1.2, hc3eq]
      exact h2buf
    refine ⟨vs, by rw [vs]; exact h2iss, by rw [vs]; exact h2max, buffer,
      by rw [vs]; exact h2fk.1, v.rtt.trans (v3rtt.trans s_rtt), v.reopen.trans (v3ro.trans s_ro),
      by rw [v.send_cold, h3_cold]; exact s_urg, by rw [v.retransmit, h3rt]; exact s_rt, by rw [v.retrans, v3ret]; exact s_us,
      by rw [v.retrans, v3ret]; exact s_ps, by rw [v.retry_since, v3os]; exact s_os,
      v.idle.trans (v3id.trans h2idle), v.keep_alive_ms.trans (v3kam.trans h2kam),
      v.user_timeout_ms.trans (v3utm.trans h2utm), fun hoff => ?_, fun hon => ?_, ?_⟩
    · have hc32 : c3 = { c2 with incarnation.last_keep_alive := seq.FAR } := by
        have h := hc3
        rw [TcpLayerHeard.heard_off_eq _ _ _ _ _ _ (h2idle.trans hoff)] at h
        exact (TcpLayerArrive.ok_inj h).symm
      rw [hc32] at v
      obtain ⟨o1, o2, o3⟩ := s_off hoff
      exact ⟨v.idle_timer.trans o1, v.keep_alive_at.trans o2, v.user_timeout_at.trans o3,
        v.keep_alive_owed.trans h2fk.2, v.keep_alive_from.trans h2kaf, v.last_heard.trans h2lh⟩
    · have hon2 : c2.idle = .On := h2idle.trans hon
      obtain ⟨k1, k2, k3, hcl⟩ := heard_on_clauses (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (c2 := c2) (c3 := c3)
        (by rw [h2kam]; exact hka_ms) (by rw [h2utm]; exact hut_ms) hon2
        (by rw [h2kam, h2utm]; intro hb; rw [hidle_iff.mpr hb] at hon; cases hon)
        (by rw [h2iss, h2una']; exact env.iss_le_una)
        (by rw [h2now]; rcases s_os with h | h <;> rw [h]; exact hos)
        hc3
      have hki_43 : c4.settings = c3.settings := by
        rcases stage_ts_any hc4a hc4b with h43e | ⟨_, -, hc4n⟩
        · rw [h43e]
        · obtain ⟨c4', hc4', hform⟩ :=
            TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
              (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val
                                   rw [h3.2.2.2]; exact env.next_lim)
          rw [hc4n] at hc4'
          obtain rfl := TcpLayerArrive.ok_inj hc4'
          revert hform
          cases sg.stamps with
          | none => intro hform; rw [hform]
          | some q0 =>
            rcases q0 with ⟨v, e⟩
            rintro ⟨_, -, hform⟩
            rw [hform]
            split <;> rfl
      have hki_54 : c5.settings = c4.settings := by
        rcases stage_ecn_any hc5a hc5b with ⟨-, _, _, hc5r⟩ | ⟨_, h54e⟩
        · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
            { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
          rw [hc5r] at hm5
          obtain rfl := TcpLayerArrive.ok_inj hm5
          rfl
        · rw [h54e]
      have hki_65 : c6.settings = c5.settings := by rw [heq]
      exact ⟨v.keep_alive_owed.trans k1, v.keep_alive_from.trans (k2.trans h2now),
        v.last_heard.trans (k3.trans h2now),
        hcl.congr v (by
          show c6.settings.keep_alive_intvl_ms = c3.settings.keep_alive_intvl_ms
          rw [hki_65, hki_54, hki_43]) (Or.inl (by
          rw [show c3.state = c2.state by rw [hc3eq], ← h52]
          rcases h5st.takesText hest with h | h | h <;> rw [h] <;> nofun)) (by
          show c6.send_buffer.len = c3.send_buffer.len
          have buf_43 : c4.send_buffer = c3.send_buffer := by
            rcases stage_ts_any hc4a hc4b with h43e | ⟨_, -, hc4n⟩
            · rw [h43e]
            · obtain ⟨c4', hc4', hform⟩ :=
                TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
                  (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val
                                       rw [h3.2.2.2]; exact env.next_lim)
              rw [hc4n] at hc4'
              obtain rfl := TcpLayerArrive.ok_inj hc4'
              revert hform
              cases sg.stamps with
              | none => intro hform; rw [hform]
              | some q0 =>
                rcases q0 with ⟨_, _⟩
                rintro ⟨_, -, hform⟩
                rw [hform]; split <;> rfl
          have buf_54 : c5.send_buffer = c4.send_buffer := by
            rcases stage_ecn_any hc5a hc5b with ⟨-, _, _, hc5r⟩ | ⟨_, h54e⟩
            · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
                { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
              rw [hc5r] at hm5
              obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
            · rw [h54e]
          have buf_65 : c6.send_buffer = c5.send_buffer := by rw [heq]
          rw [buf_65, buf_54, buf_43])⟩
    · show c6.agreed = c.agreed
      rw [heq]
      exact h5agreed
  · show c6.rtt_config = _
    rw [e6.1, h54.1, h43.1, h3.1]
  · have persist : c6.timers.persist = c2.timers.persist := by
      rw [h6per]
      exact (congrArg (·.persist) (h54.2.1.trans h43.2.1)).trans h3per
    have rtt : c6.rtt = c2.rtt := (((h43.2.2.2.2.2.trans h54.2.2.2.2).trans v56).rtt).trans v3.1
    have sent : c6.send = c2.send := e6.2.1.trans (h54.2.2.1.trans (h43.2.2.1.trans h3.2.1))
    exact hpersist.frame rfl rfl persist (by show c6.send.window = _; rw [sent])
      (by show c6.rtt.rto = _; rw [rtt]) (by show c6.now = _; rw [e6.2.2, h5now, h2now]) (by show c6.send.max = _; rw [sent])
      (by show c6.send.una = _; rw [sent]) (by show c6.send.iss = _; rw [sent])
  · show c6.send.una = _
    rw [e6.2.1, h54.2.2.1, h43.2.2.1, h3.2.1, h2una']
  · show c6.send.next.val ≤ _
    rw [e6.2.1, h54.2.2.1, h43.2.2.1, h3.2.1]
    exact h2next'
  · show c6.now = _
    rw [e6.2.2, h5now]
  · show c6.timers.time_wait = _
    rw [h6tw]
    show c5.timers.time_wait = _
    rw [h54.2.1, h43.2.1, h3tw]
    exact h2tw
  · show c6.incarnation.tw_at_far = _
    have e3 : c3.incarnation.tw_at_far = c2.incarnation.tw_at_far := by rw [hc3eq]
    rw [show c6.incarnation.tw_at_far = c5.incarnation.tw_at_far by rw [heq],
      h54.2.2.2.1.1, h43.2.2.2.2.1.1, e3]
    exact h2twf
  · show (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val)))) ∨ c6.timers = c.timers
    rcases h6wake with h | h
    · exact Or.inl h
    have e : c6.timers = c3.timers := h.trans (h54.2.1.trans h43.2.1)
    rw [e]
    rcases h3wake with h' | h'
    · exact Or.inl h'
    rw [show c3.timers = c2.timers from h']
    exact h2wake

end SliceTsSync
end TcpLayerTopDataGeneralGo
