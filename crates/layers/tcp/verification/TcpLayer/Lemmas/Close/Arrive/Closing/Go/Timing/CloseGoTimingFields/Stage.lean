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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.HoldEnd
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Rtt
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoTiming

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The ACK stage's row behind the processed CLOSING or LAST-ACK row.** The
ACK `ack` the ACK check lifts is in range; `c'` has the RTT estimator, the
retransmission state, the outstanding time, the Karn marker and the send side
of the ACK stage's row `r`, the old row's Agreed, clock and idle state, and
`r`'s retransmission timer or, entering TIME-WAIT, none. On an ACK of nothing
new `r` keeps the estimator and keeps or arms the timer at now plus the RTO;
on an ACK of new data `r` is `AckAdvancingTimers`, and once our SYN is
acknowledged `AckAdvancingKarn` and the run's `AckRttObservation`; on an ACK
of nothing new `r` is the duplicate outcome (`AckDuplicateOutcome`) of the
row `before` the SACK and ECE steps leave, which passes `DuplicateFirstGuard`
exactly when the old row does, keeps the algorithm and the cold send state but
the episode's send count, and only lowers the congestion state (`EceAckFrame`). -/
theorem close_go_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    ∃ (ack : U64) (r : conn.Conn B E),
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      ack.val ≤ c.send.max.val ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.rtt = r.rtt ∧ c'.retrans = r.retrans ∧ c'.retrans.retry_since = r.retrans.retry_since ∧
      c'.karn = r.karn ∧ c'.send = r.send ∧ c'.agreed = c.agreed ∧ c'.now = c.now ∧
      c'.idle = c.idle ∧
      (c'.timers.retransmit = r.timers.retransmit ∨
        (c2.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit =
             core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c r ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM c sg.stamps ack r.rtt
          env.rtt_valid) ∧
      (c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingTimers c r ack) ∧
      (¬ c.send.una.val < ack.val →
        ∃ before : conn.Conn B E,
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧
          (TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard before sg.window ↔
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
          TcpLayerTopCloseArriveAckSyncSpec.AckDuplicateOutcome before r sg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((sg.flags &&& arrive.ECE) != 0#u8)) ∧
          c2.congestion = r.congestion ∧ c2.send_cold = r.send_cold ∧
          before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion before.congestion) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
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
  have a_una := inRangeFacts.una_after
  have a_now := inRangeFacts.clock_kept
  have a_agreed := inRangeFacts.agreed_kept
  have a_idle := inRangeFacts.idle_kept
  have a_fa := inRangeFacts.fin_transition
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, r_dup, r_obs, -, r_adv,
      r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift hrangeInside env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  -- `c2` is `r`, or `r` moved to TIME-WAIT (CLOSING, our FIN acknowledged).
  have hcase : c2 = r ∨
      (∃ tm : conn.Timers,
        c2 = { r with
          incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases hst with h' | h' | h'
    · exfalso
      revert h
      cases hf : c.send.fin with
      | None => intro h; simp at h
      | Queued => intro h; simp at h
      | Sent at' => exact absurd hf (hcwfin h' at')
    · obtain ⟨-, tm, htm, hrtF, -⟩ := r_after.2.2 h h'
      exact Or.inr ⟨tm, htm, hrtF⟩
    · obtain ⟨-, hT⟩ := a_fa
      obtain ⟨hdrop, -⟩ := (hT h).2.2.1 h'
      cases hdrop
  have hc2 : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.retrans.retry_since = r.retrans.retry_since ∧
      c2.karn = r.karn ∧ c2.send = r.send ∧
      (c2.timers.retransmit = r.timers.retransmit ∨
        (c2.state = .TimeWait ∧ c2.timers.retransmit = seq.FAR)) ∧
      c2.congestion = r.congestion ∧ c2.send_cold = r.send_cold := by
    rcases hcase with h | ⟨tm, h, hrtF⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hrtF⟩, rfl, rfl⟩
  have e_rtt : c'.rtt = c2.rtt := by rw [hshape]
  have e_retrans : c'.retrans = c2.retrans := by rw [hshape]
  have e_os : c'.retrans.retry_since = c2.retrans.retry_since := by rw [hshape]
  have e_karn : c'.karn = c2.karn := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  have e_agreed : c'.agreed = c2.agreed := by rw [hshape]
  have e_now : c'.now = c2.now := by rw [hshape]
  have e_idle : c'.idle = c2.idle := by rw [hshape]
  refine ⟨ack, r, hlift, hrange.2, by rw [e_send]; exact a_una, e_rtt.trans hc2.1,
    e_retrans.trans hc2.2.1, e_os.trans hc2.2.2.1, e_karn.trans hc2.2.2.2.1,
    e_send.trans hc2.2.2.2.2.1, e_agreed.trans a_agreed, e_now.trans a_now,
    e_idle.trans a_idle, ?_, fun hadv => ?_, fun hsa hadv => r_obs hsa hadv,
    fun hadv => r_adv hadv, fun hadv => ?_⟩
  · rcases htm with ⟨hrt', -⟩ | ⟨htw, hrtF, -⟩
    · rw [hrt']; exact hc2.2.2.2.2.2.1
    · exact Or.inr ⟨htw, hrtF⟩
  · obtain ⟨hrtt, -, -, hrt, -⟩ := r_same hadv
    exact ⟨hrtt, hrt⟩
  · obtain ⟨mw, before, -, hprep, hbu, hbm, hbi, hbk, hba, hbs, hframe, hout⟩ := r_dup hadv
    exact ⟨before, hbu, hbm, hbi, hbk,
      TcpLayerTopDataGeneralGoReact.dupGuard_prepared_iff lwE env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong.1 hprep hbu hframe, hout,
      hc2.2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.2, hba, hbs, hframe⟩

#print axioms close_go_stage

/-- **The ECN state and retransmission timer of the processed CLOSING or
LAST-ACK row after an ACK of nothing new** (`ack`, SEG.ACK ≤ SND.UNA), for an
acceptable segment or one with the zero-window allowance, with or without a
FIN. The row keeps its state, SND.UNA, SND.MAX and the agreement; the
ECN-Echo debt takes the tail's CE step (a segment in the window only) and
`<CWR>`'s step (RFC 3168 section 6.1.3); `cwr_owed` and `reduced_until =
SND.MAX` are set by a `handle_ece` cut (section 6.1.2) or by the fast
retransmit `duplicate` starts with ECN on (at SEG.ACK = SND.UNA, no text, no
FIN), and kept otherwise; the timer hold is never cleared and is set only by
a cut at one segment, which also arms the retransmission timer at now + RTO
unless it runs later. Under a hold the timer and the end of the hold move only later. The ACK check is the shared same-ACK walk
(`same_ack_ecn_walk`, `same_ack_handle_ece`, `duplicate_ecn`), the timer the
ACK stage's (`close_go_stage`), the tail `close_tail_any`; SND.UNA stays below
our FIN (`hfin_flight`), so the row does not enter TIME-WAIT. -/
theorem close_go_same_ack_ecn_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    c'.state = c.state ∧ c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧
    c'.send.max = c.send.max ∧
    c'.ecn.ece_owed =
      (if (rxInWin c s && ce && TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn) = true then true
       else if (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
           (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg ∧
        c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤
        c'.timers.retransmit.val ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤ c'.ecn.hold_end.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
    (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val ∧
      c.ecn.hold_end.val ≤ c'.ecn.hold_end.val) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- the receive tail
  obtain ⟨-, -, k_st, -, -, -, -, -, k_send, k_agr, -, -, -, -, -, htm, -, -, -, k_ecn, k_ece, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin hseg
    hrst hsyn hack hverd hgo hrun
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have agr2 := inRangeFacts.agreed_kept
  have ece2 := inRangeFacts.ece_owed_kept
  have hu2 : c2.send.una = c.send.una := by
    rw [una2]
    split
    · rename_i h
      exact absurd (show c.send.una.val < ack.val from h) (Nat.not_lt.mpr hle)
    · rfl
  -- SND.UNA stays below our FIN: the row does not enter TIME-WAIT
  have hntw2 : c2.state ≠ .TimeWait := by
    intro htw2
    have htw' : c'.state = .TimeWait := k_st.trans htw2
    obtain ⟨at', hfs⟩ := k.tw_fin_sent htw'
    have h1 := (k.fin_acked at' hfs).mpr htw'
    have hu' : c'.send.una = c.send.una := by rw [k_send, hu2]
    have h2 := (hfin_flight at' hfs).1
    rw [hu'] at h1
    omega
  -- the walk
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
      hecev, hcall, hskip, hframe, s2una, s2max, s2has, s2last, s2agr, hdup0, hnodup0, hk30,
      timerLater, hentryE, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE env.sacked hlim env.cong hopen hgo
      hlift hle
  have hk3 : TcpLayerTopDataGeneralGoSameAckFields.EcnKeep s3 c2 ∨
      TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
    (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => hntw2 hcl.2
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  obtain ⟨c21, c22, -, c24, c25, c26⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (sg := sg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip
  -- `duplicate` on `s2`
  have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
  have hguard2 : (s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una) ↔
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window := by
    unfold TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard
    rw [s2has, s2last, frecov, fdup, frec, s2una]
  have h3 : s3.timers.retransmit = s2.timers.retransmit ∧ s3.ecn.timer_hold = s2.ecn.timer_hold ∧
      (¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → s3.ecn = s2.ecn) ∧
      ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .On →
        s3.ecn.cwr_owed = true ∧ s3.ecn.reduced_until = c.send.max) ∧
      ((ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) → c.agreed.ecn = .Off →
        s3.ecn = s2.ecn) := by
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨d1, d2, -, -, -, d6, d7⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 (hdup0 hB.1 hB.2)
      refine ⟨d1, d2, fun hnf => d6 (fun hh hl hg => hnf ⟨hB.1, hB.2.2.1, hB.2.1, hB.2.2.2.1,
          hguard2.mp ⟨hh, hl, hg⟩, hB.2.2.2.2, hB.2.2.1⟩), fun hf hon => ?_, fun hf hoff => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.2.1
        obtain ⟨d71, -⟩ := d7 g1 g2 g3
        rw [s2max] at d71
        exact d71 (by rw [s2agr]; exact hon)
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.2.1
        exact (d7 g1 g2 g3).2 (by rw [s2agr]; exact hoff)
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      refine ⟨rfl, rfl, fun _ => rfl, fun hf => absurd ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1⟩ hB,
        fun hf => absurd ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1⟩ hB⟩
  obtain ⟨d31, d32, d33, d34, d35⟩ := h3
  -- a SACK entry (RFC 6675 section 5) after the duplicate stage: not on the third
  -- duplicate ACK, whose row is already in fast recovery
  have hentry : TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 →
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) ∧
      s3.send.max = c.send.max ∧ s3.agreed.ecn = c.agreed.ecn ∧ s3.ecn = s2.ecn ∧
      s3.congestion.recovery = c.congestion.recovery := by
    intro ent
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · have run := hdup0 hB.1 hB.2
      obtain ⟨-, -, -, -, d5, d6, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 run
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · have fast := (TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold hmss2 g.1 g.2.1 g.2.2
          run).2.2.2.2.2.1
        rw [ent.2.2.2.1] at fast
        cases fast
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        have hframe3 : s3.congestion.recovery = s2.congestion.recovery ∧ s3.send = s2.send := by
          by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
          · obtain ⟨-, e, -, -, fr⟩ := rf.1 moved
            exact ⟨congrArg (·.recovery) e, fr.1⟩
          · have heard : s2.has_rx_ack_window = true := by
              cases hh : s2.has_rx_ack_window
              · exact absurd (Or.inl hh) moved
              · rfl
            have lastW : s2.last_rx_ack_window = sg.window := by
              by_contra hne
              exact moved (Or.inr hne)
            obtain ⟨dq, -, fr⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
            exact ⟨congrArg (·.recovery) dq.1, fr.1⟩
        exact ⟨fun hf => g (hguard2.mpr hf.2.2.2.2.1), (congrArg (·.max) hframe3.2).trans s2max,
          (congrArg (·.ecn) d5).trans s2agr, d6 (fun hh hl hg => g ⟨hh, hl, hg⟩),
          hframe3.1.trans frecov⟩
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      exact ⟨fun hf => hB ⟨hf.1, hf.2.2.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1⟩, s2max, s2agr, rfl,
        frecov⟩
  -- outside the third duplicate ACK the duplicate stage keeps the recovery state
  have hs3rec : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) →
      s3.congestion.recovery = c.congestion.recovery := by
    intro hnf
    by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · have run := hdup0 hB.1 hB.2
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · exact absurd ⟨hB.1, hB.2.2.1, hB.2.1, hB.2.2.2.1, hguard2.mp g, hB.2.2.2.2, hB.2.2.1⟩ hnf
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
        · obtain ⟨-, e, -, -, -⟩ := rf.1 moved
          exact (congrArg (·.recovery) e).trans frecov
        · have heard : s2.has_rx_ack_window = true := by
            cases hh : s2.has_rx_ack_window
            · exact absurd (Or.inl hh) moved
            · rfl
          have lastW : s2.last_rx_ack_window = sg.window := by
            by_contra hne
            exact moved (Or.inr hne)
          obtain ⟨dq, -, -⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
          exact (congrArg (·.recovery) dq.1).trans frecov
    · have := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
      subst this
      exact frecov
  have k32 : c2.timers.retransmit = s3.timers.retransmit := by
    rcases hk3 with k | k
    · exact k.2.1
    · exact k.2.1
  have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
    rcases hk3 with k | k
    · rw [k.1]
    · rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> rfl
  have hc2 : c2.ecn = s3.ecn ∨ (c2.congestion.recovery ≠ c.congestion.recovery ∧
      c.agreed.ecn = .On ∧
      ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) ∧
      c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max) := by
    rcases hk3 with k | k
    · exact Or.inl k.1
    · obtain ⟨nf, smax, sagr, -, srec⟩ := hentry k
      obtain ⟨ke, -, -, knone, kfast⟩ := k
      cases hon : c.agreed.ecn with
      | Off =>
        left
        rw [ke, sagr, hon]
        try rfl
      | On =>
        right
        refine ⟨?_, rfl, nf, ?_, ?_⟩
        · rw [kfast, ← srec, knone]
          intro h
          cases h
        · rw [ke, sagr, hon]
          try rfl
        · rw [ke, sagr, hon, smax]
          try rfl
  -- the processed row: the tail keeps the ACK stage's ECN state but the debt, and its timer
  have hret2 : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · exact absurd htw hntw2
  have hret : c'.timers.retransmit = s2.timers.retransmit := by rw [hret2, k32, d31]
  have hcw : c'.ecn.cwr_owed = c2.ecn.cwr_owed := by rw [k_ecn]
  have hru : c'.ecn.reduced_until = c2.ecn.reduced_until := by rw [k_ecn]
  have k_end : c'.ecn.hold_end = c2.ecn.hold_end := by rw [k_ecn]
  obtain ⟨holdLater, holdStarted⟩ := TcpLayerTopDataGeneralGoSameAckFields.same_ack_hold_later lwE
    env.sacked hlim env.cong hopen hgo hlift hle (Or.inr hntw2)
  have hhold : c'.ecn.timer_hold = s2.ecn.timer_hold := by
    have e : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
    rw [e, khold, d32]
  -- the ACK stage's timer: kept, or armed at now + RTO
  obtain ⟨ack2, r, hlift2, -, -, -, -, -, -, -, -, -, -, s_rt, s_same, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift2
  obtain rfl := TcpLayerArrive.ok_inj hlift2
  obtain ⟨-, rt1, rt2⟩ := s_same (Nat.not_lt.mpr hle)
  have hrr : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨htw, -⟩
    · exact h
    · exact absurd htw hntw2
  refine ⟨k.stays (by rw [k_st]; exact hntw2), k_agr.trans agr2, by rw [k_send, hu2],
    by rw [k_send, max2], ?_, fun hc => ?_, fun hnc hnf hrec => ?_, fun hf hon => ?_,
    fun hf hoff => ?_, fun h => ?_, fun h => ?_, fun hc hcw' => ?_, by rw [hrr]; exact rt1,
    by rw [hrr]; exact rt2, fun hh => ⟨by rw [hret]; exact timerLater hh, by rw [k_end]; exact (holdLater hh).2⟩,
    fun hnc => by rw [hret]; exact (c22 hnc).2, fun hrc hnf => ⟨fun hon => ?_, fun hoff => ?_⟩⟩
  · -- the ECN-Echo debt
    rw [k_ece]
    unfold TcpLayerTopDataGeneralGo.tailEcn
    rw [agr2]
    by_cases hA : (rxInWin c s && ce && TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn) = true <;>
      by_cases hB : (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
        (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true <;>
      simp [hA, hB, ece2]
  · rcases hc2 with k31 | ⟨-, -, -, ho, hr⟩
    · by_cases hF : (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
          TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg)
      · by_cases hon : c.agreed.ecn = .On
        · obtain ⟨a1, a2⟩ := d34 hF hon
          rw [hcw, hru, k31, a2]
          exact ⟨a1, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
        · have hoff : c.agreed.ecn = .Off := by
            cases h : c.agreed.ecn with
            | On => exact absurd h hon
            | Off => rfl
          have := hc.1
          unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
            TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
          rw [hoff] at this; simp at this
      · obtain ⟨owed, marker⟩ := c21 hc
        rw [hcw, hru, k31, d33 hF, marker]
        exact ⟨owed, Nat.le_refl _, TcpLayerTier1.eceDataEnd_le_max c.send⟩
    · rw [hcw, hru, hr]
      exact ⟨ho, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
  · rcases hc2 with k31 | ⟨hrc, -⟩
    · rw [hcw, hru, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hrec hrc
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · obtain ⟨a1, a2⟩ := d34 hf hon
      rw [hcw, hru, k31]; exact ⟨a1, a2⟩
    · exact absurd hf nf
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
        intro hc
        have := hc.1
        unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
          TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
        rw [hoff] at this; simp at this
      rw [hcw, hru, k31, d35 hf hoff, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hf nf
  · rw [hhold]; exact c24 h
  · rw [hhold] at h; exact c25 h
  · obtain ⟨a1, a2, a3⟩ := c26 hc hcw'
    exact ⟨by rw [hhold]; exact a1, by rw [hret]; exact a2,
      by rw [k_end]; exact holdStarted hc hcw', fun hfar => by rw [hret]; exact a3 hfar⟩
  · -- the SACK entry with ECN on: its marker (CWR owed, `reduced_until` at SND.MAX)
    have hent : TcpLayerTopDataGeneralGoSameAckFields.EcnEntry s3 c2 :=
      hentryE hntw2 (fun h => hrc (h.trans (hs3rec hnf)))
    obtain ⟨-, smax, sagr, -, -⟩ := hentry hent
    obtain ⟨ke, -, -, -, -⟩ := hent
    rw [hcw, hru, ke, sagr, hon, smax]
    exact ⟨rfl, rfl⟩
  · -- the SACK entry with ECN off: the ECN state kept
    have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
      intro hc
      have := hc.1
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock
        TcpLayerTopDataGeneralGoTextRecv.ecnOn at this
      rw [hoff] at this; simp at this
    rcases hc2 with k31 | ⟨-, hon, -⟩
    · rw [hcw, hru, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · rw [hoff] at hon; cases hon

#print axioms close_go_same_ack_ecn_row

/-- **The retransmission timer of the processed CLOSING or LAST-ACK row with data
outstanding** (`unacked_retransmit_armed`, RFC 6298 section 5.1), as
`closeWait_go_retransmit_armed`. With SND.UNA below SND.MAX after the arrival our FIN
(sent at `at'`, `at' + 1 = SND.MAX`, `hfin_flight`) is not acknowledged, so the ACK check
keeps the state, `owes` and the FIN (`arrive_ack_with_sync_total_detail_spec`): the row does
not enter TIME-WAIT. On an ACK of new data short of SND.MAX the ACK check leaves the timer
armed (`AckRtoArmed`); on an ACK of nothing new SND.UNA and SND.MAX are the old row's, whose
`hold` gives a running timer, the clock past the RTO or a queued FIN, and the ACK stage keeps
the estimator (`close_go_stage`) and keeps the timer or arms it at now plus the RTO
(`close_go_same_ack_ecn_row`); a FIN that is not none makes the tail owe a segment
(`close_tail_any`). -/
theorem closing_go_retransmit_armed (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hcl : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk ∨
        c.state = .Listen)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' ∨
      c'.state = .Listen := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inr hcl
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    intro hcw; rcases hcl with h | h <;> rw [h] at hcw <;> cases hcw
  have hft : HasFourTuple c.state := by rcases hcl with h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by rcases hcl with h | h <;> rw [h] <;> intro h0 <;> cases h0
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -, -, -, -,
    howes_fin, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have hfa := inRangeFacts.fin_transition
  have hu2max : c2.send.una.val < c.send.max.val := by
    have e1 : c'.send.una = c2.send.una := by rw [k_send]
    have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
    rw [e1, e2] at hlt
    exact hlt
  -- Our FIN is not acknowledged: the ACK check keeps the state, `owes` and the FIN.
  have hkeep : c2.state = c.state ∧ c2.send.fin = c.send.fin := by
    cases hf : c.send.fin with
    | Sent at' =>
      have hnot : ¬ ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) := by
        have h1 := (hfin_flight at' hf).2
        rw [a_una] at hu2max
        by_cases h : c.send.una.val < ack.val <;> simp only [h, ↓reduceIte] at hu2max ⊢ <;> omega
      obtain ⟨-, hs, -, -, hfn, -⟩ := hfa.1 (by simp only [hf]; exact decide_eq_false hnot)
      exact ⟨hs, by rw [hfn, hf]⟩
    | None =>
      obtain ⟨-, hs, -, -, hfn, -⟩ := hfa.1 (by simp only [hf])
      exact ⟨hs, by rw [hfn, hf]⟩
    | Queued =>
      obtain ⟨-, hs, -, -, hfn, -⟩ := hfa.1 (by simp only [hf])
      exact ⟨hs, by rw [hfn, hf]⟩
  have h2nc : c2.state ≠ .Closed := by rw [hkeep.1]; rcases hcl with h | h <;> rw [h] <;> nofun
  have h2ntw : c2.state ≠ .TimeWait := by rw [hkeep.1]; exact hntw
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · exact absurd htw h2ntw
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hackmax : ack.val < c.send.max.val := by
      rw [a_una] at hu2max; simp only [hadv, ↓reduceIte] at hu2max; exact hu2max
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        hft hntw hrto hclk hnow (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (Or.inl (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle hfin_flight
    obtain ⟨ack1, r, hl1, -, -, r_rtt, -, -, -, -, -, -, -, -, r_same, -⟩ :=
      close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
    rw [hlift] at hl1
    obtain rfl := TcpLayerArrive.ok_inj hl1
    have e_rtt : c'.rtt = c.rtt := r_rtt.trans (r_same hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [e_rtt]) e_hold hclk))
      · rcases hcl with h0 | h0 <;> rw [h0] at h <;> cases h
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [e_rtt]; omega)))

#print axioms closing_go_retransmit_armed

end Stage

end TcpLayerTopCloseArriveClosingGoTiming
