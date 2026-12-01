import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersBurstSentSentFacts
import TcpLayerTopTimersTickRow
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersEmitRow
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersRowEmit
import TcpLayerTopHandshakeConnOps
import TcpLayerTopTimersSendRfc
import TcpLayerTopTimersSendEndpoint
import TcpLayerTopTimersReset
import TcpLayerTopDataRing
import TcpLayerTopFrame
import TcpLayerTopFrameHost
import TcpLayerTopFrameHostDue
import TcpLayerTopDataRelOnTime
import TcpLayerTopHandshakeIcmpSpecsReading
import TcpLayerTopHandshakeIcmpSpecsFlightAbort
import TcpLayerTopHandshakeIcmpSpecsUpsert
import TcpLayerTopHandshakeIcmpSpecsHostReads
import TcpLayerTopHandshakeHostLog
import TcpLayerTopDataCong
import TcpLayerTopDataKept
import TcpLayerTopTimersProgress


/-! # TcpLayerTopTimersRowUnsent: what sent keeps of the static send state -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4B_UnsentRel
open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
open TcpLayerTopFrameHostDue
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private def SendStaticEq {B E : Type} (row x : conn.Conn B E) : Prop :=
  x.generation = row.generation ∧ x.incarnation.ends = row.incarnation.ends ∧
  x.bound = row.bound ∧ x.reports = row.reports ∧ x.reset = row.reset ∧
  x.now = row.now ∧
  x.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
  (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  (HasFourTuple x.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
  (x.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
  (x.incarnation.state = .Listen ↔ row.incarnation.state = .Listen)

private theorem sent_cold_static {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row x y : conn.Conn B E) (pl : output.Plan) (m0 e0 t0 : U64)
    (hx : SendStaticEq row x)
    (hsc : output.Conn.sent_cold iR iM eR eM x pl m0 e0 t0 = ok y) :
    SendStaticEq row y := by
  have htail : ∀ (x0 : conn.Conn B E), SendStaticEq row x0 →
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM x0 pl m0 e0 t0 = ok y →
      SendStaticEq row y := by
    intro x0 hx0 htl
    unfold TcpLayerTopTimersEmitSent.sentColdTail at htl
    simp only [lift, bind_ok] at htl
    obtain ⟨s1, hs1_tl, htl⟩ := bind_ok_inv htl
    have hs1_s : SendStaticEq row s1 := by
      split at hs1_tl
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1_tl
        obtain rfl := ok_inj hs1_tl
        repeat' split
        all_goals exact hx0
      · obtain rfl := ok_inj hs1_tl; exact hx0
    obtain ⟨⟨e, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨s2, hs2_tl, htl⟩ := bind_ok_inv htl
    have hs2_s : SendStaticEq row s2 := by
      split at hs2_tl
      · obtain ⟨mask, hmask, hdef⟩ :=
          TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
            { s1 with
              incarnation := { s1.incarnation with
                agreed := { s1.incarnation.agreed with ecn := e },
                ecn := { s1.incarnation.ecn with cwr_owed := false } } }
        rw [hmask] at hs2_tl
        obtain rfl := ok_inj hs2_tl
        exact ⟨hs1_s.1, hs1_s.2.1, hs1_s.2.2.1, hs1_s.2.2.2.1, hs1_s.2.2.2.2.1,
          hs1_s.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.1,
          hdef.trans hs1_s.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.1, hs1_s.2.2.2.2.2.2.2.2.2.1,
          hs1_s.2.2.2.2.2.2.2.2.2.2⟩
      · obtain rfl := ok_inj hs2_tl; exact hs1_s
    obtain ⟨⟨r, _⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    obtain ⟨sc, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b2, _, htl⟩ := bind_ok_inv htl
    obtain ⟨sc1, _, htl⟩ := bind_ok_inv htl
    obtain ⟨b3, _, htl⟩ := bind_ok_inv htl
    obtain ⟨i4, _, htl⟩ := bind_ok_inv htl
    obtain ⟨⟨s, b4⟩, _, htl⟩ := bind_ok_inv htl; simp only [uncurry_apply_pair] at htl
    split at htl
    · split at htl
      · obtain rfl := ok_inj htl; exact hs2_s
      · obtain rfl := ok_inj htl; exact hs2_s
    · obtain rfl := ok_inj htl; exact hs2_s
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hsc
  dsimp only at hsc
  have hx' : ∀ sc', SendStaticEq row { x with incarnation := { x.incarnation with send_cold := sc' } } :=
    fun _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
  split at hsc
  · split at hsc
    · obtain rfl := ok_inj hsc; exact hx
    · exact htail _ (hx' _) hsc
  · exact htail _ (hx' _) hsc

private theorem sent_static_tup {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row self5 : conn.Conn B E) (plan : output.Plan) (end1 now : U64) (tc5 : Bool)
    (h5_s : SendStaticEq row self5)
    {tup : conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 × U8 × Bool × U16 × U64 ×
      U64 × conn.Ends × U64 × Usize × conn.Agreed × U64 × U64 × U64 × U64 × U64 × U64 ×
      conn.Sending × conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp × Option U64 ×
      fictionet_core.rtt.TcpConfig × conn.Opened × conn.Isn × U8 × conn.Answered × U64 ×
      U64 × U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
      conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState × conn.SendCold ×
      conn.RecvCold × conn.Cc × Bool × Option conn.RecoveryExit × conn.Settings × Bool × Bool × U64 × conn.Bound × conn.Reset ×
      U64 × conn.Reports × conn.ReopenState × assemble.Runs E × ring.Ring B × ring.Ring B ×
      assemble.Runs E × Bool}
    (htup : (if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (row.incarnation.send.max = self5.incarnation.send.una)))) ||
        (((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
        (plan.seq < row.incarnation.send.max)) then do
      let rto ← conn.Conn.rto_ms iR iM eR eM self5
      let (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
        «at», i35, i36, i37, i38, i39, s5, r10, c2, t1, minRtt, tc1, o2, i40, i41,
        a3, i42, i43, iLka, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, b10, rexB,
        s6, b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16,
        timer_changed2) ←
        if plan.text > 0#u64 then do
          let i49 ← seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text
          let i52 := self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)
          let self6 ←
            if i52 != 0#u8 then
              output.Conn.sent_cold iR iM eR eM { self5 with incarnation := { self5.incarnation with
                send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
                plan row.incarnation.send.max end1 now
            else
              ok { self5 with incarnation := { self5.incarnation with
                send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
          let (i53, b14) ←
            if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc5)
          ok (self6.incarnation.state, self6.incarnation.ack_owed,
            self6.incarnation.idle, self6.incarnation.resend,
            self6.incarnation.keep_alive_owed, self6.incarnation.ts_recent,
            self6.incarnation.cold_mask, self6.incarnation.has_rx_ack_window,
            self6.incarnation.last_rx_ack_window, self6.incarnation.last_ack_sent,
            now, self6.incarnation.ends,
            self6.incarnation.tx_base_sum, self6.incarnation.tx_max_len,
            self6.incarnation.agreed, self6.incarnation.timers.retransmit, i53,
            self6.incarnation.timers.time_wait, self6.incarnation.timers.ack,
            self6.incarnation.timers.idle, self6.incarnation.timers.wake,
            self6.incarnation.send, self6.incarnation.recv,
            self6.incarnation.congestion, self6.incarnation.rtt,
            self6.incarnation.min_rtt_sample, self6.incarnation.rtt_config, self6.incarnation.opened,
            self6.incarnation.isn, self6.incarnation.probes_unanswered,
            self6.incarnation.probe_answered, self6.incarnation.last_heard,
            self6.incarnation.keep_alive_from, self6.incarnation.last_keep_alive, self6.incarnation.outstanding_since,
            self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
            self6.incarnation.soft_error, self6.incarnation.retrans,
            self6.incarnation.karn, self6.incarnation.challenge,
            self6.incarnation.ecn, self6.incarnation.send_cold,
            self6.incarnation.recv_cold, self6.incarnation.cc,
            self6.incarnation.tw_at_far, self6.recovery_exit, self6.settings, self6.owes,
            self6.changed, self6.now, self6.bound, self6.reset,
            self6.generation, self6.reports, self6.reopen, self6.sacked,
            self6.send_buffer, self6.recv_buffer, self6.early, b14)
        else
          ok (self5.incarnation.state, self5.incarnation.ack_owed,
            self5.incarnation.idle, self5.incarnation.resend,
            self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
            self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
            self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
            self5.incarnation.last_send, self5.incarnation.ends,
            self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
            self5.incarnation.agreed, self5.incarnation.timers.retransmit,
            self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
            self5.incarnation.timers.ack, self5.incarnation.timers.idle,
            self5.incarnation.timers.wake, self5.incarnation.send,
            self5.incarnation.recv, self5.incarnation.congestion,
            self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
            self5.incarnation.opened, self5.incarnation.isn,
            self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
            self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
            self5.incarnation.last_keep_alive,
            self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
            self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
            self5.incarnation.retrans, self5.incarnation.karn,
            self5.incarnation.challenge, self5.incarnation.ecn,
            self5.incarnation.send_cold, self5.incarnation.recv_cold,
            self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
            self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
            self5.generation, self5.reports, self5.reopen, self5.sacked,
            self5.send_buffer, self5.recv_buffer, self5.early, tc5)
      let (i49, s7, rl2, es2, b14) ←
        if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
            (row.incarnation.send.max = self5.incarnation.send.una)) then do
          let (fh, first_deferred) ←
            match rl1.first_handoff with
            | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
            | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
          let wireSince ←
            if row.incarnation.send.max = s5.una then
              if end1 > row.incarnation.send.max then ok now else ok rl1.una_since
            else ok rl1.una_since
          let (i50, i51, fh1, b15, es3) ←
            if first_deferred then do
              let fh2 ← if end1 > row.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
              ok (rl1.retry_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
            else do
              let (i52, i53, b16) ←
                if ((«at» = seq.FAR) || es1.timer_hold) && (row.incarnation.send.max = s5.una) then ok (now, 0#u8, false)
                else ok (rl1.retry_since, rl1.retransmissions, rl1.r1_advised)
              ok (i52, i53, fh, b16, es1)
          let (es4, at1) ←
            if first_deferred then do
              let i52 ← if es3.timer_hold then ok «at» else ok (core.num.U64.saturating_add now rto)
              ok (es3, i52)
            else ok (es3, core.num.U64.saturating_add now rto)
          let (i52, b16) ←
            if ((«at» = seq.FAR) && (¬ es4.timer_hold)) || (at1 > «at») then ok (at1, true) else ok («at», timer_changed2)
          ok (i52, s5, { rl1 with una_since := wireSince, retry_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 },
            es4, b16)
        else do
          let (i50, b15) ←
            if ((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
              (plan.seq < row.incarnation.send.max)
            then
              if core.num.U64.saturating_add now rto > «at»
              then ok (core.num.U64.saturating_add now rto, true)
              else ok («at», timer_changed2)
            else ok («at», timer_changed2)
          ok (i50, s5, rl1, es1, b15)
      ok (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
        i49, i35, i36, i37, i38, i39, s7, r10, c2, t1, minRtt, tc1, o2, i40, i41, a3,
        i42, i43, iLka, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, b10, rexB, s6,
        b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16, b14)
    else
      ok (self5.incarnation.state, self5.incarnation.ack_owed,
        self5.incarnation.idle, self5.incarnation.resend,
        self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
        self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
        self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
        self5.incarnation.last_send, self5.incarnation.ends,
        self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
        self5.incarnation.agreed, self5.incarnation.timers.retransmit,
        self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
        self5.incarnation.timers.ack, self5.incarnation.timers.idle,
        self5.incarnation.timers.wake, self5.incarnation.send,
        self5.incarnation.recv, self5.incarnation.congestion,
        self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
        self5.incarnation.opened, self5.incarnation.isn,
        self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
        self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
        self5.incarnation.last_keep_alive,
        self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
        self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
        self5.incarnation.retrans, self5.incarnation.karn,
        self5.incarnation.challenge, self5.incarnation.ecn,
        self5.incarnation.send_cold, self5.incarnation.recv_cold,
        self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
        self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
        self5.generation, self5.reports, self5.reopen, self5.sacked,
        self5.send_buffer, self5.recv_buffer, self5.early, tc5)) = ok tup) :
    ∃ (self5b : conn.Conn B E) (tc_b : Bool), SendStaticEq row self5b ∧
      tup = (self5b.incarnation.state, self5b.incarnation.ack_owed,
        self5b.incarnation.idle, self5b.incarnation.resend,
        self5b.incarnation.keep_alive_owed, self5b.incarnation.ts_recent,
        self5b.incarnation.cold_mask, self5b.incarnation.has_rx_ack_window,
        self5b.incarnation.last_rx_ack_window, self5b.incarnation.last_ack_sent,
        self5b.incarnation.last_send, self5b.incarnation.ends,
        self5b.incarnation.tx_base_sum, self5b.incarnation.tx_max_len,
        self5b.incarnation.agreed, self5b.incarnation.timers.retransmit,
        self5b.incarnation.timers.persist, self5b.incarnation.timers.time_wait,
        self5b.incarnation.timers.ack, self5b.incarnation.timers.idle,
        self5b.incarnation.timers.wake, self5b.incarnation.send,
        self5b.incarnation.recv, self5b.incarnation.congestion,
        self5b.incarnation.rtt, self5b.incarnation.min_rtt_sample, self5b.incarnation.rtt_config,
        self5b.incarnation.opened, self5b.incarnation.isn,
        self5b.incarnation.probes_unanswered, self5b.incarnation.probe_answered,
        self5b.incarnation.last_heard, self5b.incarnation.keep_alive_from,
        self5b.incarnation.last_keep_alive,
        self5b.incarnation.outstanding_since, self5b.incarnation.keep_alive_at,
        self5b.incarnation.user_timeout_at, self5b.incarnation.soft_error,
        self5b.incarnation.retrans, self5b.incarnation.karn,
        self5b.incarnation.challenge, self5b.incarnation.ecn,
        self5b.incarnation.send_cold, self5b.incarnation.recv_cold,
        self5b.incarnation.cc, self5b.incarnation.tw_at_far, self5b.recovery_exit, self5b.settings,
        self5b.owes, self5b.changed, self5b.now, self5b.bound, self5b.reset,
        self5b.generation, self5b.reports, self5b.reopen, self5b.sacked,
        self5b.send_buffer, self5b.recv_buffer, self5b.early, tc_b) := by
  split at htup
  · obtain ⟨rto, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup1, htup1, htup⟩ := bind_ok_inv htup
    have hs5a : ∃ (self5a : conn.Conn B E) (tc_a : Bool), SendStaticEq row self5a ∧
        tup1 = (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, self5a.incarnation.timers.retransmit,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.min_rtt_sample, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.last_keep_alive,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          self5a.incarnation.retrans, self5a.incarnation.karn,
          self5a.incarnation.challenge, self5a.incarnation.ecn,
          self5a.incarnation.send_cold, self5a.incarnation.recv_cold,
          self5a.incarnation.cc, self5a.incarnation.tw_at_far, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, tc_a) := by
      split at htup1
      · obtain ⟨i49, _, htup1⟩ := bind_ok_inv htup1
        obtain ⟨self6a, hs6a, htup1⟩ := bind_ok_inv htup1
        have h6a_s : SendStaticEq row self6a := by
          split at hs6a
          · exact sent_cold_static iR iM eR eM row _ self6a _ _ _ _
              (by exact ⟨h5_s.1, h5_s.2.1, h5_s.2.2.1, h5_s.2.2.2.1, h5_s.2.2.2.2.1,
                h5_s.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.2.1,
                h5_s.2.2.2.2.2.2.2.2.1, h5_s.2.2.2.2.2.2.2.2.2.1,
                h5_s.2.2.2.2.2.2.2.2.2.2⟩) hs6a
          · obtain rfl := ok_inj hs6a; exact h5_s
        obtain ⟨⟨i53, b14⟩, _, htup1⟩ := bind_ok_inv htup1
        simp only [uncurry_apply_pair] at htup1
        obtain rfl := ok_inj htup1
        exact ⟨{ self6a with incarnation := { self6a.incarnation with
          last_send := now, timers := { self6a.incarnation.timers with persist := i53 } } },
          b14, h6a_s, rfl⟩
      · obtain rfl := ok_inj htup1; exact ⟨self5, _, h5_s, rfl⟩
    obtain ⟨self5a, tc_a, h5a_s, rfl⟩ := hs5a
    split at htup
    · obtain ⟨⟨i49, s7, rl2, es2, b14⟩, hblk, htup⟩ := bind_ok_inv htup
      simp only [uncurry_apply_pair] at htup
      obtain rfl := ok_inj htup
      obtain ⟨⟨fh, first_deferred⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨wireSince, _, hblk⟩ := bind_ok_inv hblk
      obtain ⟨⟨i50, i51, fh1, b15, es3⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨⟨es4, at1⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨⟨i52, b16⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨rfl, hs7⟩ := Prod.mk.inj (ok_inj hblk)
      obtain ⟨rfl, hrl2⟩ := Prod.mk.inj hs7
      obtain ⟨rfl, hes2⟩ := Prod.mk.inj hrl2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hes2
      exact ⟨{ self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i52 },
        retrans := { self5a.incarnation.retrans with
          una_since := wireSince, retry_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 },
        ecn := es4 } }, b16, h5a_s, rfl⟩
    · -- no first rearm: the fast-retransmit rearm (N14) moves only the retransmit deadline
      obtain ⟨⟨i49, s7, rl2, es2, b14⟩, hblk, htup⟩ := bind_ok_inv htup
      simp only [uncurry_apply_pair] at htup
      obtain rfl := ok_inj htup
      obtain ⟨⟨i50, b16⟩, _, hblk⟩ := bind_ok_inv hblk; simp only [uncurry_apply_pair] at hblk
      obtain ⟨rfl, hs7⟩ := Prod.mk.inj (ok_inj hblk)
      obtain ⟨rfl, hrl2⟩ := Prod.mk.inj hs7
      obtain ⟨rfl, hes2⟩ := Prod.mk.inj hrl2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hes2
      exact ⟨{ self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i50 } } }, b16, h5a_s, rfl⟩
  · exact ⟨self5, tc5, h5_s, (ok_inj htup).symm⟩

theorem sent_static_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (b : output.Built) (now : U64)
    (hsent : output.Conn.sent iR iM eR eM row b now = ok after) :
    after.generation = row.generation ∧
    after.incarnation.ends = row.incarnation.ends ∧
    after.bound = row.bound ∧
    after.reports = row.reports ∧
    after.reset = row.reset ∧
    after.now = row.now ∧
    after.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed ∧
    (after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (HasFourTuple after.incarnation.state ↔ HasFourTuple row.incarnation.state) ∧
    (after.incarnation.state = .Closed ↔ row.incarnation.state = .Closed) ∧
    (after.incarnation.state = .Listen ↔ row.incarnation.state = .Listen) := by
  unfold output.Conn.sent at hsent
  obtain ⟨⟨r1, br⟩, hr1, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have hr1_eq : r1 = row.incarnation.resend := by
    cases h : row.incarnation.resend <;> simp [h] at hr1 <;> exact hr1.1.symm
  have hrow_r1 : ({ row with incarnation := { row.incarnation with resend := r1 } } : conn.Conn B E) = row := by
    cases row; simp [hr1_eq]
  obtain ⟨⟨self1, plan⟩, hs1, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  rw [hrow_r1] at hs1
  have h1_static : self1.generation = row.generation ∧ self1.incarnation.ends = row.incarnation.ends ∧
      self1.bound = row.bound ∧ self1.reports = row.reports ∧ self1.reset = row.reset ∧
      self1.now = row.now ∧ self1.incarnation.retrans = row.incarnation.retrans ∧
      self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self1.incarnation.state = row.incarnation.state := by
    have h_resent_static : ∀ (c_in c_out : conn.Conn B E) (start text prev_max : U64),
        output.Conn.resent iR iM eR eM c_in start text prev_max = ok c_out →
        c_out.generation = c_in.generation ∧ c_out.incarnation.ends = c_in.incarnation.ends ∧
        c_out.bound = c_in.bound ∧ c_out.reports = c_in.reports ∧ c_out.reset = c_in.reset ∧
        c_out.now = c_in.now ∧ c_out.incarnation.retrans = c_in.incarnation.retrans ∧
        c_out.incarnation.cold_mask = c_in.incarnation.cold_mask ∧
        c_out.incarnation.state = c_in.incarnation.state := by
      intro c_in c_out start text prev_max hres_ok
      unfold output.Conn.resent at hres_ok
      split at hres_ok
      · obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, hres_ok⟩ := bind_ok_inv hres_ok
        have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
        cases hrep : c_in.incarnation.congestion.repair <;> cases hres : c_in.incarnation.resend <;>
          simp only [hrep, hres, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hsub] at hres_ok
        all_goals
          first
          | (obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          | (split at hres_ok <;> (obtain rfl := ok_inj hres_ok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    split at hs1
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c0, hc0, hs1_t⟩ := bind_ok_inv hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1_t)
      split at hc0
      · exact h_resent_static _ c0 _ _ _ hc0
      · obtain ⟨bwa, _, hc0_b⟩ := bind_ok_inv hc0
        split at hc0_b
        · obtain rfl := ok_inj hc0_b; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact h_resent_static _ c0 _ _ _ hc0_b
  let StaticEq : conn.Conn B E → Prop := SendStaticEq row
  have h1_s : StaticEq self1 :=
    ⟨h1_static.1, h1_static.2.1, h1_static.2.2.1, h1_static.2.2.2.1, h1_static.2.2.2.2.1,
      h1_static.2.2.2.2.2.1, congrArg conn.RetransLimits.negative_advice_owed h1_static.2.2.2.2.2.2.1,
      by rw [h1_static.2.2.2.2.2.2.2.1],
      by rw [h1_static.2.2.2.2.2.2.2.2], by rw [h1_static.2.2.2.2.2.2.2.2],
      by rw [h1_static.2.2.2.2.2.2.2.2]⟩
  simp only [lift, bind_ok] at hsent
  obtain ⟨idle, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self2, hs2, hsent⟩ := bind_ok_inv hsent
  have h2_s : StaticEq self2 := by
    split at hs2
    · rw [TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
      obtain rfl := ok_inj hs2; exact h1_s
    · obtain rfl := ok_inj hs2; exact h1_s
  obtain ⟨⟨self3, end1⟩, hs3, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  refine (fun h3_s : StaticEq self3 => ?_) (by
    split at hs3
    · obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact h2_s
    · obtain ⟨self3f, hs3f, hs3⟩ := bind_ok_inv hs3
      have h3f_s : StaticEq self3f := by
        split at hs3f
        · obtain ⟨_, _, hs3f⟩ := bind_ok_inv hs3f
          rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs3f
          obtain rfl := ok_inj hs3f
          refine ⟨h2_s.1, h2_s.2.1, h2_s.2.2.1, h2_s.2.2.2.1, h2_s.2.2.2.2.1,
            h2_s.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.1, h2_s.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
          · change HasFourTuple (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) ↔ HasFourTuple row.incarnation.state
            rw [← h2_s.2.2.2.2.2.2.2.2.1]
            cases self2.incarnation.state <;> simp [HasFourTuple]
          · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Closed ↔
                row.incarnation.state = conn.State.Closed
            rw [← h2_s.2.2.2.2.2.2.2.2.2.1]
            cases self2.incarnation.state <;> simp
          · change (match self2.incarnation.state with
              | .SynReceived | .Established => conn.State.FinWait1
              | .CloseWait => conn.State.LastAck | s => s) = conn.State.Listen ↔
                row.incarnation.state = conn.State.Listen
            rw [← h2_s.2.2.2.2.2.2.2.2.2.2]
            cases self2.incarnation.state <;> simp
        · obtain rfl := ok_inj hs3f; exact h2_s
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact h3f_s)
  obtain ⟨⟨s_st, b1_st⟩, hs_st, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨self4, hs4, hsent⟩ := bind_ok_inv hsent
  refine (fun h4_s : StaticEq self4 => ?_) (by
    rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
    repeat' split at hs4
    all_goals (obtain rfl := ok_inj hs4; exact h3_s))
  obtain ⟨i1_5, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨i2_5, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨self5, tc5⟩, hs5, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  refine (fun h5_s : StaticEq self5 => ?_) (by
    split at hs5
    · obtain ⟨⟨i4_5, tc1_5⟩, _, hs5⟩ := bind_ok_inv hs5
      simp only [uncurry_apply_pair, lift, bind_ok] at hs5
      obtain ⟨c5, hc5, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      split at hc5
      · unfold arrive.Conn.offered_syn at hc5
        simp only [lift, bind_ok] at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
      · unfold arrive.Conn.offered at hc5
        simp only [lift, bind_ok] at hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain ⟨_, _, hc5⟩ := bind_ok_inv hc5
        obtain rfl := ok_inj hc5; exact h4_s
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5); exact h4_s)
  obtain ⟨tup, htup, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self5b, tc_b, h5b_s, htup_eq⟩ :=
    sent_static_tup iR iM eR eM row self5 plan end1 now tc5 h5_s htup
  obtain ⟨self6, hs6, hsent⟩ := bind_ok_inv hsent
  have h6_s : StaticEq self6 := by
    rw [htup_eq] at hs6
    dsimp only at hs6
    split at hs6
    · split at hs6
      · split at hs6
        · exact sent_cold_static iR iM eR eM row _ self6 _ _ _ _ h5b_s hs6
        · obtain rfl := ok_inj hs6; exact h5b_s
      · obtain rfl := ok_inj hs6; exact h5b_s
    · obtain rfl := ok_inj hs6; exact h5b_s
  obtain ⟨_, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨i27_s, tc2_s⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨self7, hs7, hsent⟩ := bind_ok_inv hsent
  have h7_s : StaticEq self7 := by
    split at hs7
    · unfold alive.Conn.arm_idle at hs7
      obtain ⟨⟨s_arm, _⟩, hs_arm, hs7⟩ := bind_ok_inv hs7; simp only [uncurry_apply_pair] at hs7
      have hs_arm_eq : s_arm = self6.incarnation.state := by
        cases hst : self6.incarnation.state <;> simp [hst] at hs_arm <;> exact hs_arm.1.symm
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain ⟨_, _, hs7⟩ := bind_ok_inv hs7
      obtain rfl := ok_inj hs7
      refine ⟨h6_s.1, h6_s.2.1, h6_s.2.2.1, h6_s.2.2.2.1, h6_s.2.2.2.2.1, h6_s.2.2.2.2.2.1,
        h6_s.2.2.2.2.2.2.1, h6_s.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · change HasFourTuple s_arm ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.1
      · change s_arm = .Closed ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.2.1
      · change s_arm = .Listen ↔ _; rw [hs_arm_eq]; exact h6_s.2.2.2.2.2.2.2.2.2.2
    · obtain rfl := ok_inj hs7; exact h6_s
  obtain ⟨self8, hs8, hsent⟩ := bind_ok_inv hsent
  have h8_s : StaticEq self8 := by
    split at hs8
    · obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8; obtain rfl := ok_inj hs8; exact h7_s
    · obtain rfl := ok_inj hs8; exact h7_s
  obtain ⟨⟨self9, _⟩, hs9, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have h9_s : StaticEq self9 := by
    split at hs9
    · obtain ⟨⟨_, _⟩, _, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      obtain ⟨_, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact h8_s
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact h8_s
  obtain ⟨⟨f_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨r9_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨ka1_s, _⟩, _, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  obtain ⟨⟨r10_s, _⟩, hr10, hsent⟩ := bind_ok_inv hsent; simp only [uncurry_apply_pair] at hsent
  have hr10_eq : r10_s = self9.reset := by
    cases hsr : self9.reset <;> (simp [hsr] at hr10; exact hr10.1.symm)
  split at hsent <;>
    (obtain rfl := ok_inj hsent; exact ⟨h9_s.1, h9_s.2.1, h9_s.2.2.1, h9_s.2.2.2.1,
      hr10_eq.trans h9_s.2.2.2.2.1, h9_s.2.2.2.2.2.1, h9_s.2.2.2.2.2.2.1, h9_s.2.2.2.2.2.2.2.1,
      h9_s.2.2.2.2.2.2.2.2⟩)

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent
