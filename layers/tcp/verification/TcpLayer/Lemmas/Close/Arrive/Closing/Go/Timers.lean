import TcpLayer.Inv.TopInv.RtoFloor
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # Timer clauses of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoTimers`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment." LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Section 3.6.1: "When a connection is closed actively, it MUST linger in
the TIME-WAIT state for a time 2xMSL."

On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the row `c2`
and an acceptable segment, the processed row `c'` is read from the ACK
stage's row (`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec`:
`after_ack` leaves it when our FIN stays unacknowledged, and moves a CLOSING
row whose FIN the ACK covers to TIME-WAIT) and the receive tail
(`TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any`), for an acceptable segment or one
with the zero-window allowance, with or without a FIN (a FIN on a row the ACK moved to
TIME-WAIT restarts the 2 MSL timer at the row's clock, the same deadline).

* `close_go_timer_clauses`: the timer, idle, persist and reopen clauses of
  `ProcRowOk` for `c'` (`rto_floor`, `persist_floor`, `persist_at_una`,
  `time_wait_only`, `user_timeout_valid`, `idle_positive_and_eligible`,
  `idle_deadlines_exact`, `timers_wake_eq`, `from_tw_clear`), the timer and
  clock rows of `slot_wf`, and the TIME-WAIT timer of a row the ACK moved to
  TIME-WAIT: `min (now + 2 MSL) FAR`, with its far flag. After an ACK of our
  SYN (SND.UNA = ISS) the RTO range comes from
  `TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec`.
* `closing_time_wait_exact`: `time_wait_exact` against the new log: the
  CLOSING log `p` (not in TIME-WAIT) followed by the arrival `x` at the row's
  clock and only `cwndReduced` events, in TIME-WAIT, has its TIME-WAIT anchor
  at `x.t` (`twAnchor`), so the row's 2 MSL timer is `twAnchor + 2 MSL`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo (IdleClauses)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoTimers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- Two timer sets with the same six deadlines are equal. -/
private theorem timers_eq {x y : conn.Timers} (h1 : x.retransmit = y.retransmit)
    (h2 : x.persist = y.persist) (h3 : x.time_wait = y.time_wait) (h4 : x.ack = y.ack)
    (h5 : x.idle = y.idle) (h6 : x.wake = y.wake) : x = y := by
  cases x
  cases y
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

variable {M Bf Rn Rw Ow : Type}

/-- **The timer clauses of the processed CLOSING or LAST-ACK row** (see the module
comment). -/
theorem close_go_timer_clauses {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) :
    -- NotBeforeInv, at the slot
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (ClosingTimerInactive c' →
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
       (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧
        c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val =
      min c'.timers.retransmit.val
        (min c'.timers.ack.val
          (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∧
    -- RowsInv.reopen_saved_sync, at the slot
    c'.reopen.from_tw = false ∧
    -- the timer and clock rows of `slot_wf`
    (c'.keep_alive_ms = seq.FAR ∨
      (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨
      (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔
      (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧
    c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧
    c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) := by
  obtain ⟨-, -, k_st, k_now, k_rtt, k_retrans, k_os, k_reopen, k_send, k_agr, k_idle, k_kam,
    k_utm, t_off, t_on, htail, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have holdFloor := fun held => (holdClock hft
    (fun h => by rw [h] at hst; rcases hst with h | h | h <;> cases h) held).2.floor
  have hncl : c.state ≠ .Closed := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr : c.state ≠ .SynReceived := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have hwf := hRows.slot_wf at_ c hslot
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).outstanding_since
  have o_lh := (hwf.connected hft).last_heard
  have o_ps := (hwf.connected hft).probe_since
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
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
  have held2 : c.ecn.timer_hold = true → c2.ecn.timer_hold = true :=
    (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift hrangeInside env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo).1
  have held' : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun on => by
    rw [k_ecn]; exact held2 on
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hnxt2 := inRangeFacts.next_after
  have hnow2 := inRangeFacts.clock_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hidle2 := inRangeFacts.idle_kept
  have hkam2 := inRangeFacts.keep_alive_ms_kept
  have hutm2 := inRangeFacts.user_timeout_ms_kept
  have hlh2 := inRangeFacts.last_heard_kept
  have hkaf2 := inRangeFacts.keep_alive_from_kept
  have hfa := inRangeFacts.fin_transition
  -- The ACK stage's row `r`.
  obtain ⟨step3, c3, r, hrun3, r_st, r_now, -, -, -, -, r_kao, -, r_pers, r_tw, r_same, -, r_obs,
      r_held, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift hrangeInside env.state env.cold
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
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (r.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases hst with h' | h' | h'
    · exfalso
      have hns := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h' hrfin
      revert h
      cases hf : c.send.fin with
      | None => intro h; simp at h
      | Queued => intro h; simp at h
      | Sent at' => exact absurd hf (hns at')
    · exact Or.inr (r_after.2.2 h h').2
    · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
      cases hdrop
  have hcr : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.reopen = r.reopen ∧ c2.keep_alive_owed = r.keep_alive_owed := by
    rcases hcase with h | ⟨tm, h, -⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- The receive tail's timers, a FIN on the TIME-WAIT row included: that restart is at `c2`'s
  -- clock, where the ACK entered TIME-WAIT, so the timers are `c2`'s.
  have T : c'.timers.retransmit = c2.timers.retransmit ∧
      c'.timers.time_wait = c2.timers.time_wait ∧ c'.timers.persist = c2.timers.persist ∧
      (c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c2.timers) ∧
      c'.incarnation.tw_at_far = c2.incarnation.tw_at_far ∧
      (c2.idle = .Off → c'.timers = c2.timers ∧ c'.keep_alive_at = c2.keep_alive_at ∧
        c'.user_timeout_at = c2.user_timeout_at) ∧
      (c2.idle = .On →
        (c2.keep_alive_ms = seq.FAR ∨
          (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
        (c2.user_timeout_ms = seq.FAR ∨
          (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
        ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
        c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
        IdleClauses c') := by
    rcases htail with normal | ⟨tw2, rtF, ackF, pF, iF, twv, wk, kaF, utF, farF⟩
    · exact ⟨normal.1, normal.2.2⟩
    · rcases hcase with h | ⟨tm, h, hrtF, hackF, hpF, hiF, htwv, hwk⟩
      · exfalso
        rw [h, r_st] at tw2
        exact hntw tw2
      · have n2 : c2.now = r.now := by rw [h]
        have e2 : c2.timers = tm := by rw [h]
        have etw : c'.timers.time_wait = c2.timers.time_wait := by
          rw [e2]
          apply UScalar.eq_of_val_eq
          rw [twv, htwv, n2]
        have eq : c'.timers = c2.timers := by
          rw [e2] at etw ⊢
          exact timers_eq (rtF.trans hrtF.symm) (pF.trans hpF.symm) etw (ackF.trans hackF.symm)
            (iF.trans hiF.symm) (by rw [wk, hwk, etw])
        have ka2 : c2.keep_alive_at = seq.FAR := by rw [h]
        have ut2 : c2.user_timeout_at = seq.FAR := by rw [h]
        have st' : c'.state = .TimeWait := k_st.trans tw2
        refine ⟨by rw [eq], by rw [eq], by rw [eq], Or.inr eq,
          by rw [farF, n2, h], fun _ => ⟨eq, kaF.trans ka2.symm, utF.trans ut2.symm⟩,
          fun _ _ _ _ _ _ => ⟨?_, ?_, ?_, fun ne => absurd utF ne, fun ne => absurd iF ne⟩⟩
        · rw [iF, kaF, utF, Nat.min_self]
        · rw [kaF]; simp [keepAliveDeadline, st']
        · rw [utF]; simp [userTimeoutDeadline, st']
  obtain ⟨hrt, htwT, hpersT, hwake, k_twf, hoffT, hon'⟩ := T
  have hoff : c2.idle = .Off → c'.timers = c2.timers ∧ c'.keep_alive_at = c2.keep_alive_at ∧
      c'.user_timeout_at = c2.user_timeout_at ∧ c'.keep_alive_owed = c2.keep_alive_owed ∧
      c'.keep_alive_from = c2.keep_alive_from ∧ c'.last_heard = c2.last_heard := fun h =>
    ⟨(hoffT h).1, (hoffT h).2.1, (hoffT h).2.2, (t_off h).1, (t_off h).2.1, (t_off h).2.2⟩
  have hon : c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c2.now ∧ c'.last_heard = c2.now ∧
      IdleClauses c' := fun a1 a2 a3 a4 a5 a6 =>
    ⟨(t_on a1 a2 a3 a4 a5 a6).1, (t_on a1 a2 a3 a4 a5 a6).2.1, (t_on a1 a2 a3 a4 a5 a6).2.2,
      hon' a1 a2 a3 a4 a5 a6⟩
  have kNow : c'.now = c.now := k_now.trans hnow2
  have waited (same : c2 = r) : PersistWaited c c' :=
    r_pers.frame rfl (hpersT.trans (by rw [same])) (by rw [k_rtt, same]) (by rw [k_now, same])
      (by rw [k_send, same]) (by rw [k_send, same]) (by rw [k_send, same])
  -- The RTO range of the ACK stage's row.
  have rRange : 1000 ≤ r.rtt.rto.val ∧ r.rtt.rto.val ≤ 60000 := by
    by_cases hadv : c.send.una.val < ack.val
    · by_cases hsa : c.send.iss.val < c.send.una.val
      · exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
          (r_obs hsa hadv).2 (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
      · have heq : c.send.una = c.send.iss :=
          UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
        obtain ⟨step5, c5, hrun5, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift hrangeInside env.state env.cold
            env.send_buf env.flight.planning env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight
        rw [hgo] at hrun5
        obtain ⟨-, hc5⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun5)
        obtain ⟨x, valid, cfg, began, obs, -⟩ := syn heq hadv
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began o_rlo o_rhi
        rw [← hcr.1, hc5]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c5) obs
          (cfg.trans (hNB.rtt_min_floor at_ c hslot).2) lo hi
    · rw [(r_same hadv).1]; exact ⟨o_rlo, o_rhi⟩
  -- SND.UNA's time, the outstanding time and the probe time of `r`.
  have rClocks : r.retrans.una_since.val ≤ c.now.val ∧ r.outstanding_since.val ≤ c.now.val ∧
      (r.retrans.probe_since = seq.FAR ∨ r.retrans.probe_since.val ≤ c.now.val) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨us, ps, os, -, -, -⟩, -, -, -⟩ := r_adv hadv
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_of_eq (congrArg UScalar.val us.1)
      · change r.incarnation.outstanding_since.val ≤ _
        rcases os with h | h <;> rw [h]
        · exact o_os
      · change r.incarnation.retrans.probe_since = _ ∨ r.incarnation.retrans.probe_since.val ≤ _
        rcases ps with h | h <;> rw [h]
        · exact o_ps
        · exact Or.inl rfl
    · obtain ⟨-, -, -, -, us, ps, os, -, -⟩ := r_same hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us.1 with h | h <;> rw [h]
        · exact o_us
      · rcases os with h | h <;> rw [h]
        · exact o_os
      · rcases ps with h | h <;> rw [h]
        · exact o_ps
        · exact Or.inl rfl
  -- The idle deadlines of `c2` with idle off.
  have c2IdleOff : c.idle = .Off →
      c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR := by
    intro hoff0
    obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
    have rOff : r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
        r.user_timeout_at = c.user_timeout_at := by
      by_cases hadv : c.send.una.val < ack.val
      · exact (r_adv hadv).2.1 hoff0
      · exact (r_same hadv).2.2.2.2.2.2.2.1 hoff0
    have cFar : c.timers.idle = seq.FAR := by
      apply UScalar.eq_of_val_eq
      rw [d_min, f_ka, f_ut, Nat.min_self]
    rcases hcase with h | ⟨tm, h, -, -, -, hi, -⟩ <;> rw [h]
    · exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · exact ⟨hi, rfl, rfl⟩
  -- The idle clauses.
  have hidle_cl : (c'.user_timeout_at ≠ seq.FAR →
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
      c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      have hoff2 : c2.idle = .Off := hidle2.trans hid0
      obtain ⟨e_tm, e_ka, e_ut, e_kao, e_kaf, e_lh⟩ := hoff hoff2
      obtain ⟨w1, w2, w3⟩ := c2IdleOff hid0
      obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨-, -, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := e_ka.trans w2
      have ut' : c'.user_timeout_at = seq.FAR := e_ut.trans w3
      have kao' : c'.keep_alive_owed = conn.KeepAlive.No :=
        (e_kao.trans (hcr.2.2.2.2.trans r_kao)).trans f_kao
      have hfar_idle : c'.timers.idle = seq.FAR := by rw [e_tm]; exact w1
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun hon' => by rw [k_idle, hidle2, hid0] at hon'; cases hon'⟩,
        by rw [e_kaf, hkaf2, kNow]; exact o_kaf, by rw [e_lh, hlh2, kNow]; exact o_lh⟩
    | On =>
      have hon2 : c2.idle = .On := hidle2.trans hid0
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := hon hon2 (by rw [hkam2]; exact o_kam)
        (by rw [hutm2]; exact o_utm)
        (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        (by
          rw [hiss2, huna2]
          have := env.iss_le_una
          split <;> omega)
        (by rw [hcr.2.2.1, hnow2]; exact rClocks.2.1)
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff' => by rw [k_idle, hidle2, hid0] at hoff'; cases hoff'),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩⟩,
        by rw [e_kaf, k_now], by rw [e_lh, k_now]⟩
  refine ⟨?rto, ?persistFloor, ?persistWake, ?twExact, ?twOnly, hidle_cl.1, hidle_cl.2.1,
    hidle_cl.2.2.1, ?wake, ?fromTw, by rw [k_kam, hkam2]; exact o_kam,
    by rw [k_utm, hutm2]; exact o_utm, by rw [k_idle, k_kam, k_utm, hidle2, hkam2, hutm2]; exact o_iff,
    by rw [k_rtt, hcr.1]; exact rRange.1, by rw [k_rtt, hcr.1]; exact rRange.2,
    hidle_cl.2.2.2.1,
    by rw [k_retrans, hcr.2.1, kNow]; exact rClocks.1,
    by rw [k_os, hcr.2.2.1, kNow]; exact rClocks.2.1,
    hidle_cl.2.2.2.2,
    by rw [k_retrans, hcr.2.1, kNow]; exact rClocks.2.2⟩
  case rto =>
    intro finite
    rw [hrt] at finite ⊢
    rw [kNow]
    rcases hcase with h | ⟨tm, h, hrtF, -⟩
    · subst h
      by_cases hadv : c.send.una.val < ack.val
      · obtain ⟨⟨-, -, -, rt, -, -⟩, -, -, -⟩ := r_adv hadv
        exact rtoFloorOf_ack holdFloor k_rtt rRange.1
          (fun on _ => held' on) rt finite
      · obtain ⟨hrtt, -, -, ⟨hrt_or, -⟩, -⟩ := r_same hadv
        rcases hrt_or with same | armed
        · rw [same] at finite ⊢
          exact rtoFloorOf_kept held' (k_rtt.trans hrtt) (hNB.rto_floor at_ c inc hact finite)
        · rw [armed]
          exact ⟨c.now.val, le_rfl,
            rtoFloorOf_deadline (k_rtt.trans hrtt) o_rlo (le_of_eq rfl)⟩
    · rw [h] at finite
      exact absurd hrtF finite
  case persistFloor =>
    intro finite
    rcases hcase with h | ⟨tm, h, -, -, hpF, -⟩
    · exact (waited h).floor (by rw [kNow]) (by rw [k_rtt, hcr.1]; have := rRange.1; omega)
        (hNB.persist_floor at_ c inc hact) finite
    · exact absurd (hpersT.trans (by rw [h]; exact hpF)) finite
  case persistWake =>
    rcases hcase with h | ⟨tm, h, -, -, hpF, -⟩
    · have cursor := inRangeFacts.cursor (hwf.connected hft).una_le_next (hwf.connected hft).next_le_max
        hrangeInside.high
      refine (waited h).wake (by rw [k_send]; exact cursor.1) (by rw [k_send]; exact cursor.2) fun kept finite => ?_
      have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
      have e1 : c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) := by rw [k_send, hnxt2]
      have e2 : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
        rw [k_send, huna2]
      rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
      · left
        rw [e1, e2]
        by_cases hadv : c.send.una.val < ack.val
        · have hlt : c.send.next < ack := by
            change c.send.next.val < ack.val
            rw [eq]; exact hadv
          simp only [hadv, ↓reduceIte, hlt]
        · simp only [hadv, ↓reduceIte]
          exact eq
      · right
        refine ⟨by rw [k_agr, hagr2]; exact stamps, ?_⟩
        rw [kept]
        exact bound.trans (Nat.add_le_add_right hclk 1)
    · exact fun finite => absurd (hpersT.trans (by rw [h]; exact hpF)) finite
  case twExact =>
    intro tw
    rcases hcase with h | ⟨tm, h, -, -, -, -, htwv, -⟩
    · exfalso
      rw [k_st, h, r_st] at tw
      exact hntw tw
    · rw [htwT, k_twf, h]
      exact ⟨by rw [r_now] at htwv; exact htwv, by rw [r_now]⟩
  case twOnly =>
    intro ntw
    rcases hcase with h | ⟨tm, h, -⟩
    · obtain ⟨old_tw, old_far⟩ := hNB.time_wait_only at_ c hslot ⟨hntw, Or.inl (by
        rcases hst with state | state | state <;> rw [state] <;> exact conn.State.noConfusion)⟩
      rw [htwT, k_twf, h]
      exact ⟨r_tw.1.trans old_tw, r_tw.2.1.trans old_far⟩
    · exfalso
      exact ntw.1 (k_st.trans (by rw [h]))
  case wake =>
    rcases hwake with h | h
    · exact h
    · rw [h]
      rcases hcase with h2 | ⟨tm, h2, hrtF, hackF, hpF, hiF, htwv, hwk⟩
      · rw [h2]
        rcases r_tw.2.2 with h3 | h3
        · exact h3
        · rw [h3]; exact hNB.timers_wake_eq at_ c hslot
      · rw [h2]
        change tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val
          (min tm.persist.val tm.idle.val)))
        have hle : tm.time_wait.val ≤ seq.FAR.val := by rw [htwv]; exact Nat.min_le_right _ _
        rw [hwk, hrtF, hackF, hpF, hiF]
        simp only [Nat.min_self, Nat.min_eq_left hle, Nat.min_eq_right hle]
  case fromTw =>
    rw [k_reopen, hcr.2.2.2.1]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr

#print axioms close_go_timer_clauses

/-- `cwndReduced` events leave the TIME-WAIT anchor where it was. -/
theorem twAnchor_cwnd (a : Agreed) (p ws : List Event)
    (hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws) :
    twAnchor a (p ++ ws) = twAnchor a p := by
  refine TcpLayerTopDataGeneralGoAdvRow.cwnd_list (twAnchor a) (fun q t => ?_) p ws hws
  have wait : timeWait a (q ++ [.cwndReduced t]) = timeWait a q :=
    (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs a q t).time_wait
  unfold twAnchor
  rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases seen : timeWait a q <;> simp [wait, seen]

/-- **`time_wait_exact` against the new log, CLOSING -> TIME-WAIT** (RFC 9293 sections
3.10.7.4 and 3.6.1). The log `p` of a row not yet in TIME-WAIT, followed by the arrival `x` and
only `cwndReduced` events, in TIME-WAIT, has its TIME-WAIT anchor at `x.t`: the time-wait timer
was started on this arrival. A row whose 2 MSL timer is `min (x.t + 2 MSL) FAR`, with its far
flag, meets `NotBeforeInv.time_wait_exact` against that log. -/
theorem closing_time_wait_exact {B E : Type} (a : Agreed) (p ws : List Event) (x : Rx)
    (row : conn.Conn B E)
    (hpre : timeWait a p = false)
    (hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws)
    (hpost : timeWait a (p ++ [.received x] ++ ws) = true)
    (htw : row.timers.time_wait.val = min (x.t + 2 * mslMs) seq.FAR.val)
    (hfar : row.incarnation.tw_at_far = decide (x.t + 2 * mslMs = seq.FAR.val)) :
    row.timers.time_wait.val =
      min (twAnchor a (p ++ [.received x] ++ ws) + 2 * mslMs) seq.FAR.val ∧
    row.incarnation.tw_at_far =
      decide (twAnchor a (p ++ [.received x] ++ ws) + 2 * mslMs = seq.FAR.val) := by
  have wait : timeWait a (p ++ [.received x] ++ ws) = timeWait a (p ++ [.received x]) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (timeWait a)
      (fun q t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs a q t).time_wait) _ ws hws
  have anchor : twAnchor a (p ++ [.received x] ++ ws) = x.t := by
    rw [twAnchor_cwnd a _ ws hws]
    exact TcpLayerTopCloseArriveRfc.twAnchor_snoc_received_enter a p x hpre (wait.symm.trans hpost)
  rw [anchor]
  exact ⟨htw, hfar⟩

#print axioms closing_time_wait_exact

end TcpLayerTopCloseArriveClosingGoTimers
