import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.Tick.Specs.PostRestoreTwTimers
import TcpLayer.Lemmas.Handshake.Tick.Specs.SynR1RowSound
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Min5Perm
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option hygiene false in
/-- The steps of `retransmit_timeout` before the R2 test, on a SYN row: the
Limited Transmit clear, the start time, the R2 time, the count and the R1
bookkeeping. Uses `hcl`, `hel`, `huna'`, `pab`, `cm1`, `b1`, `b2`, `rep1`. -/
local macro "rto_prefix" : tactic => `(tactic| (
  unfold output.Conn.retransmit_timeout
  rw [hcl, bind_ok]
  apply bind_ok_congr (a := c.incarnation.retrans.retry_since)
  · simp [huna']
  try simp only [uncurry_apply_pair]
  rw [hel, bind_ok]
  apply bind_ok_congr (a := (c.settings, c.incarnation.retrans.r2_syn_ms))
  · simp [huna']
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := pab)
  · simp only [pab]; cases c.incarnation.probe_answered <;> rfl
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := synCount c)
  · by_cases hus : c.incarnation.retrans.retry_since < seq.FAR <;> simp [synCount, hus, huna']
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := (cm1, b1, b2, c.settings, rep1))
  · split
    · rename_i hcond
      have hf : synR1Fire c = true := by
        simp only [synR1Fire]; simp only [Bool.and_eq_true] at hcond ⊢; exact hcond.1
      cases ha : c.incarnation.retrans.r1_advised
      · have hn : synR1New c = true := by simp only [synR1New, hf, ha]; rfl
        cases hrep : c.settings.reports
        · have ho : synR1On c = false := by simp only [synR1On, hn, hrep, repOn]; rfl
          simp only [ha, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, cm1, b1, b2, rep1, hf, hn,
            synR1Reports, ho] <;> rfl
        · have ho : synR1On c = true := by simp only [synR1On, hn, hrep, repOn]; rfl
          simp only [ha, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, cm1, b1, b2, rep1, hf, hn,
            synR1Reports, ho] <;> rfl
      · have hn : synR1New c = false := by simp only [synR1New, hf, ha]; rfl
        have ho : synR1On c = false := by simp only [synR1On, hn]; rfl
        simp only [ha, ↓reduceIte, bind_ok, cm1, b1, b2, rep1, hf, hn, synR1Reports, ho] <;> rfl
    · rename_i hcond
      have hf : synR1Fire c = false := by
        cases hf : synR1Fire c
        · rfl
        · exfalso; apply hcond
          simp only [synR1Fire, Bool.and_eq_true] at hf
          simp only [Bool.and_eq_true]
          exact ⟨hf, by simp [huna']⟩
      have hn : synR1New c = false := by simp only [synR1New, hf]; rfl
      have ho : synR1On c = false := by simp only [synR1On, hn]; rfl
      simp only [cm1, b1, b2, rep1, hf, hn, synR1Reports, ho, Bool.false_eq_true, ↓reduceIte] <;> rfl
  try simp only [uncurry_apply_pair]))

/-- The end of `tick` (delayed ACK, persist stop, wake settle) on any row keeps its
state, generation, retry fields, RTT, retransmission deadline and reports. -/
private theorem tick_tail_exists {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r : conn.Conn B E) (now : U64) :
    ∃ c', (do
      let b3 ← seq.reached r.incarnation.timers.ack now
      let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (r.incarnation.ack_owed, r.incarnation.timers.ack)
      let b5 ← seq.reached r.incarnation.timers.persist now
      let i2 ← conn.Conn.unsent bR bM eR eM
        { r with incarnation.ack_owed := b4, incarnation.timers := { r.incarnation.timers with ack := i1 } }
      let (s, b6) ← match r.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, false)
        | conn.State.Listen => ok (conn.State.Listen, false)
        | conn.State.SynSent => ok (conn.State.SynSent, true)
        | conn.State.SynReceived => ok (conn.State.SynReceived, true)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
      let i3 ← if b5 && (((i2 = 0#u64) || (r.incarnation.send.max != r.incarnation.send.una)) || b6)
        then ok seq.FAR else ok r.incarnation.timers.persist
      let t ← conn.Timers.settle { r.incarnation.timers with persist := i3, ack := i1 }
      ok { r with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok c' ∧
      c'.state = r.state ∧ c'.generation = r.generation ∧ c'.retrans = r.retrans ∧
      c'.rtt = r.rtt ∧ c'.timers.retransmit = r.timers.retransmit ∧ c'.reports = r.reports := by
  refine syn_bind_cont (P := fun _ => True) ⟨_, rfl, trivial⟩ ?_
  intro b3 _
  refine syn_bind_cont (P := fun _ => True) ?_ ?_
  · split <;> exact ⟨_, rfl, trivial⟩
  rintro ⟨b4, i1⟩ -
  refine syn_bind_cont (P := fun _ => True) ⟨_, rfl, trivial⟩ ?_
  intro b5 _
  obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
    { r with incarnation.ack_owed := b4, incarnation.timers := { r.incarnation.timers with ack := i1 } }
  refine syn_bind_cont (P := fun _ => True) ⟨u, hu, trivial⟩ ?_
  intro i2 _
  refine syn_bind_cont (P := fun p : conn.State × Bool => p.1 = r.incarnation.state) ?_ ?_
  · cases r.incarnation.state <;> exact ⟨_, rfl, rfl⟩
  rintro ⟨st, b6⟩ hst
  refine syn_bind_cont (P := fun _ => True) ?_ ?_
  · split <;> exact ⟨_, rfl, trivial⟩
  intro i3 _
  obtain ⟨w, hw, _⟩ := TcpEffect.settle_exists { r.incarnation.timers with persist := i3, ack := i1 }
  refine syn_bind_cont
    (P := fun t => t = { { r.incarnation.timers with persist := i3, ack := i1 } with wake := w })
    ⟨_, hw, rfl⟩ ?_
  rintro t rfl
  exact ⟨_, rfl, hst, rfl, rfl, rfl, rfl, rfl⟩

set_option hygiene false in
/-- The ACK, persist and settle steps at the end of `tick` on the row `s2`.
Uses `ackDue`, `b4`, `i1`, `perDue`, `i3`, `hu`, `hw_out`, `hst2`, `hsyn'`. -/
local macro "tick_tail" : tactic => `(tactic| (
  rw [TcpLayerTier1.reached_eq_ne_far, bind_ok]
  apply bind_ok_congr (a := (b4, i1))
  · simp only [b4, i1, ackDue]; split <;> rfl
  simp only [uncurry_apply_pair]
  rw [TcpLayerTier1.reached_eq_ne_far, bind_ok, hu, bind_ok]
  apply bind_ok_congr (a := (s2.incarnation.state, true))
  · rw [hst2]; rcases hsyn' with h | h <;> rw [h]
  simp only [uncurry_apply_pair, Bool.or_true, Bool.and_true]
  apply bind_ok_congr (a := i3)
  · simp only [i3, perDue]; split <;> rfl
  rw [hw_out, bind_ok]))

theorem tick_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hnow : c.now.val ≤ now.val)
    (hrst : c.reset = .None)
    (hcms : ColdMaskSound c)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hcg : CongestionWf c.congestion c.cc.cubic)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_hi : c.send.max.val < seq.LIMIT.val)
    (htw_far : c.timers.time_wait = seq.FAR ∧ c.tw_at_far = false)
    (hid_min : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val) :
    ∃ (c' : conn.Conn B E) (out : TickSynOutcome c now),
      output.Conn.tick bR bM eR eM c now = ok c' ∧
      (match out with
       | .noTimerDue _ => c' = { c with now := now }
       | .idleClosed _ _ =>
           ∃ rs : conn.ReopenState,
             rs.from_tw = false ∧ rs.saved = none ∧
             c' = { c with
               incarnation.state := .Closed, owes := false, incarnation.ack_owed := false, changed := true,
               incarnation.keep_alive_owed := conn.KeepAlive.No,
               incarnation.cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
               now := now,
               incarnation.timers := conn.Timers.NONE,
               incarnation.send := { c.send with fin := .None },
               incarnation.retrans.first_handoff := .None,
               send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
               recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
               early := { c.early with len := 0#usize, dropped := 0#u64 },
               incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
               incarnation.tw_at_far := false,
               reports := { c.reports with
                 close := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
                 pending := true },
               reopen := rs,
               sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }
       | .r2Expired _ _ _ =>
           (c.state = .SynReceived → c.reopen.from_tw = true → c.reopen.saved.isSome = true →
             ∃ s1 : conn.Conn B E,
               s1.now = now ∧ s1.owes = true ∧ s1.reopen = c.reopen ∧
               s1.cold_mask = (synR1Row c).cold_mask ∧
               s1.send = c.send ∧ s1.recv = c.recv ∧ s1.retrans = (synR1Row c).retrans ∧
               s1.reports = synR1Reports c ∧
               ∃ c_tw : conn.Conn B E,
                 arrive.Conn.restore_time_wait bR bM eR eM s1 = ok c_tw ∧
                 (do
                   let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
                   if b4 then
                     arrive.Conn.close_row bR bM eR eM
                       { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
                   else ok c_tw) = ok c') ∧
           (c.state = .SynReceived → ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
             c.opened = .Passive →
             c'.state = .Listen ∧ c'.owes = true ∧ c'.ack_owed = false ∧
             c'.reset = .None ∧ c'.timers = conn.Timers.NONE ∧
             (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             c'.now = now ∧ c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧
             c'.reopen.from_tw = false ∧ c'.tw_at_far = false ∧ c'.reopen.saved = none ∧
             c'.reports = synR1Reports c ∧
             c'.send.fin = .None ∧ c'.send_buffer.storage = c.send_buffer.storage ∧ c'.send_buffer.len = 0#usize ∧
             c'.recv_buffer.storage = c.recv_buffer.storage ∧ c'.recv_buffer.len = 0#usize ∧
             c'.recv.fin = false ∧ c'.early.rows = c.early.rows ∧ c'.early.len = 0#usize ∧
             c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = { c.challenge with count := 0#u32 } ∧
             c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
             c'.idle = c.idle ∧ c'.rtt_config = c.rtt_config) ∧
           (c.state = .SynSent ∨
             (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) ∧ c.opened = .Active) →
             c'.state = .Closed ∧ c'.owes = false ∧ c'.ack_owed = false ∧
             c'.reset = .None ∧ c'.timers = conn.Timers.NONE ∧
             (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
             c'.now = now ∧ c'.generation = c.generation ∧
             c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
             c'.keep_alive_owed = conn.KeepAlive.No ∧
             c'.reopen.from_tw = false ∧ c'.tw_at_far = false ∧ c'.reopen.saved = none ∧
             c'.reports = { synR1Reports c with close := conn.CloseReport.Aborted, pending := true } ∧
             c'.send.fin = .None ∧ c'.send_buffer.storage = c.send_buffer.storage ∧ c'.send_buffer.len = 0#usize ∧
             c'.recv_buffer.storage = c.recv_buffer.storage ∧ c'.recv_buffer.len = 0#usize ∧
             c'.early.rows = c.early.rows ∧ c'.early.len = 0#usize ∧
             c'.sacked.rows = c.sacked.rows ∧ c'.sacked.len = 0#usize ∧
             c'.recv.edge = c.recv.edge ∧ c'.recv.next = c.recv.next ∧
             c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
             c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
             c'.idle = c.idle ∧ c'.rtt_config = c.rtt_config)
       | .stayedLive _ rtoFired _ _ =>
           c'.state = c.state ∧ c'.owes = true ∧ c'.now = now ∧
           c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
           c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
           c'.agreed = c.agreed ∧ c'.reset = c.reset ∧
           (c'.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
           ColdMaskSound c' ∧
           c'.timers.time_wait = seq.FAR ∧ c'.tw_at_far = false ∧
           c'.timers.wake.val = min c'.timers.retransmit.val (min c'.timers.persist.val
             (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
           c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
           c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
           c'.send.window = c.send.window ∧ c'.send.max_window = c.send.max_window ∧
           c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
           c'.send_buffer = c.send_buffer ∧ c'.send.fin = c.send.fin ∧
           c'.recv = c.recv ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
           c'.ts_recent = c.ts_recent ∧ c'.recv_cold = c.recv_cold ∧
           c'.rtt_config = c.rtt_config ∧ (RttProofs.tcp c'.rtt).Bounded ∧
           CongestionWf c'.congestion c'.cc.cubic ∧
           c'.settings = c.settings ∧
           c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.nagle = c.nagle ∧ c'.idle = c.idle ∧
           c'.ack_delay_ms = c.ack_delay_ms ∧ c'.keep_alive_ms = c.keep_alive_ms ∧
           c'.user_timeout_ms = c.user_timeout_ms ∧
           (c'.keep_alive_owed = c.keep_alive_owed ∨ c'.keep_alive_owed = conn.KeepAlive.No) ∧
           c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
           c'.last_heard = c.last_heard ∧ c'.outstanding_since = c.outstanding_since ∧
           c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
           c'.offer_timestamps = c.offer_timestamps ∧
           c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.retrans.una_since = c.retrans.una_since ∧
           c'.retrans.probe_since = c.retrans.probe_since ∧
           c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
           c'.reports.close = c.reports.close ∧
           c'.reports.urgent = c.reports.urgent ∧ c'.reports.urgent_remaining = c.reports.urgent_remaining ∧
           c'.reports.icmp = c.reports.icmp ∧
           (rtoFired = false →
             c'.rtt = c.rtt ∧ c'.congestion = c.congestion ∧ c'.cc = c.cc ∧
             c'.send.next = c.send.next ∧ c'.resend = c.resend ∧
             c'.karn = c.karn ∧ c'.sacked = c.sacked ∧
             c'.retrans = c.retrans ∧ c'.reports = c.reports ∧
             c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
             c'.ecn.reduced_until = (if c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val
               then TcpLayerTier1.eceDataEnd c.send else c.ecn.reduced_until) ∧
             (c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val →
               c'.timers.retransmit = seq.FAR ∧ c'.ecn.timer_hold = false) ∧
             (c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val →
               c'.timers.retransmit = c.timers.retransmit ∧ c'.ecn.timer_hold = c.ecn.timer_hold)) ∧
           (rtoFired = true →
             c'.timers.retransmit.val = min (now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max ∧
             RttProofs.tcp c'.rtt = RttSpec.FiniteTcp.expire ⟨RttProofs.config c.rtt_config, hvalid⟩ (RttProofs.tcp c.rtt) true ∧
             c'.retrans.retransmissions = synCount c ∧
             c'.retrans.r1_advised = (if synR1Fire c then true else c.retrans.r1_advised) ∧
             c'.retrans.negative_advice_owed = (if synR1Fire c then true else c.retrans.negative_advice_owed) ∧
             c'.reports.r1 = (if synR1On c then true else c.reports.r1) ∧
             c'.reports.pending = (if synR1On c then true else c.reports.pending) ∧
             (c.send.max ≠ c.send.una →
               c'.send.next = c.send.iss ∧ c'.resend = conn.Resend.No ∧
               c'.karn.active = false ∧ c'.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 } ∧
               c'.ecn.timer_hold = false ∧
               (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
               (c.agreed.ecn = .Off → c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.send.max)) ∧
             (c.send.max = c.send.una →
               c'.send.next = c.send.next ∧ c'.resend = c.resend ∧ c'.karn = c.karn ∧
               c'.sacked = c.sacked ∧
               c'.ecn = { c.ecn with reduced_until :=
                 (TcpLayerTier1.waitingFirstReducedUntil c.send true) } ∧
               c'.congestion = { c.congestion with recover := c.send.iss } ∧ c'.cc = c.cc)) ∧
           (c.timers.ack ≠ seq.FAR ∧ c.timers.ack.val ≤ now.val → c'.ack_owed = true ∧ c'.timers.ack = seq.FAR) ∧
           (c.timers.ack = seq.FAR ∨ now.val < c.timers.ack.val → c'.ack_owed = c.ack_owed ∧ c'.timers.ack = c.timers.ack) ∧
           (c.timers.persist ≠ seq.FAR ∧ c.timers.persist.val ≤ now.val → c'.timers.persist = seq.FAR) ∧
           (c.timers.persist = seq.FAR ∨ now.val < c.timers.persist.val →
             c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR)
       | .heldDeferredRelease _ _ _ _ =>
           ∃ ready r2 : conn.Conn B E,
             ready.state = c.state ∧ ready.send = c.send ∧ ready.retrans = c.retrans ∧
             ready.rtt = c.rtt ∧ ready.ecn.timer_hold = false ∧
             ready.timers.retransmit.val = min (c.retrans.retry_since.val + c.rtt.rto.val) seq.FAR.val ∧
             (if ready.timers.retransmit.val ≤ now.val ∧ ready.timers.retransmit.val < seq.FAR.val
              then output.Conn.retransmit_timeout bR bM eR eM ready now = ok r2 else r2 = ready) ∧
             c'.state = r2.state ∧ c'.generation = r2.generation ∧ c'.retrans = r2.retrans ∧
             c'.rtt = r2.rtt ∧ c'.timers.retransmit = r2.timers.retransmit ∧ c'.reports = r2.reports) := by
  have hsyn' : c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived := hsyn
  have huna' : c.incarnation.send.una = c.incarnation.send.iss := huna_eq
  dsimp only
  unfold output.Conn.tick
  have hnow_step : (if now > c.now then ok now else ok c.now) = ok now := by
    by_cases hgt : now > c.now
    · simp [hgt]
    · have heq : c.now = now := UScalar.eq_of_val_eq (by
        have : ¬ now.val > c.now.val := hgt; omega)
      simp [hgt, heq]
  rw [hnow_step, bind_ok]
  have htw : conn.Conn.time_wait_due bR bM eR eM { c with now := now } now = ok false := by
    rewrite [conn.Conn.time_wait_due_eq]
    rcases hsyn' with h | h <;> simp [h, bind_ok]
  rw [htw, bind_ok, TcpLayerTier1.reached_eq_ne_far, bind_ok]
  by_cases hw : ((c.incarnation.timers.wake != seq.FAR) && (c.incarnation.timers.wake <= now)) = true
  · have hw_p : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hw
      exact ⟨hw.1, hw.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
    let c0 : conn.Conn B E := { c with owes := true, now := now }
    obtain ⟨b1, s1, hid_call, hid_ut, hid_not_ut⟩ := idle_due_syn_spec bR bM eR eM c0 now hsyn huna_eq hrst
    rw [hid_call, bind_ok, uncurry_apply_pair]
    by_cases hi_due : UtDueSyn c now
    · obtain ⟨hb1, rs, hrs_ft, hrs_act, hs1_eq⟩ := hid_ut hi_due
      subst hb1; subst hs1_eq
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ⟨_, .idleClosed hw_p hi_due, rfl, ⟨rs, hrs_ft, hrs_act, rfl⟩⟩
    · obtain ⟨hid_not, hid_yes⟩ := hid_not_ut hi_due
      have hs1_facts : b1 = false ∧ s1.incarnation.state = c.incarnation.state ∧ s1.owes = true ∧
          s1.now = now ∧
          s1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          s1.incarnation.timers.persist = c.incarnation.timers.persist ∧
          s1.incarnation.timers.time_wait = seq.FAR ∧ s1.incarnation.timers.ack = c.incarnation.timers.ack ∧
          s1.incarnation.timers.idle.val = min s1.incarnation.keep_alive_at.val s1.incarnation.user_timeout_at.val ∧
          s1.incarnation.send = c.incarnation.send ∧ s1.incarnation.recv = c.incarnation.recv ∧
          s1.incarnation.agreed = c.incarnation.agreed ∧
          s1.incarnation.congestion = c.incarnation.congestion ∧ s1.incarnation.rtt = c.incarnation.rtt ∧
          s1.incarnation.rtt_config = c.incarnation.rtt_config ∧
          s1.incarnation.cc = c.incarnation.cc ∧ s1.incarnation.ecn = c.incarnation.ecn ∧
          s1.incarnation.karn = c.incarnation.karn ∧ s1.sacked = c.sacked ∧
          s1.incarnation.retrans = c.incarnation.retrans ∧ s1.reports = c.reports ∧ s1.reopen = c.reopen ∧
          s1.incarnation.cold_mask = c.incarnation.cold_mask ∧
          s1.incarnation.ack_owed = c.incarnation.ack_owed ∧ s1.incarnation.resend = c.incarnation.resend ∧
          s1.incarnation.opened = c.incarnation.opened ∧ s1.settings = c.settings ∧
          s1.incarnation.idle = c.incarnation.idle ∧
          s1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
          s1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
          s1.incarnation.probe_answered = c.incarnation.probe_answered ∧
          s1.incarnation.last_heard = c.incarnation.last_heard ∧
          s1.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
          s1.incarnation.challenge = c.incarnation.challenge ∧ s1.generation = c.generation ∧
          s1.incarnation.ends = c.incarnation.ends ∧ s1.bound = c.bound ∧ s1.reset = c.reset ∧
          s1.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
          s1.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
          s1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
          s1.incarnation.last_send = c.incarnation.last_send ∧
          s1.incarnation.ts_recent = c.incarnation.ts_recent ∧ s1.incarnation.recv_cold = c.incarnation.recv_cold ∧
          s1.incarnation.send_cold = c.incarnation.send_cold ∧ s1.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
          s1.send_buffer = c.send_buffer ∧ s1.recv_buffer = c.recv_buffer ∧ s1.early = c.early ∧
          ColdMaskSound s1 := by
        by_cases hid : c.timers.idle ≠ seq.FAR ∧ c.timers.idle.val ≤ now.val
        · obtain ⟨hb1, ka, ut, idle1, w, hs1_eq, hka_far, _, hid_ut_eq, _⟩ := hid_yes hid
          subst hb1; subst hs1_eq
          have hmin_id : idle1.val = min ka.val ut.val := by
            rw [hid_ut_eq, hka_far, seq.FAR_val_max]
            have hle : ut.val ≤ U64.max := by scalar_tac
            omega
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, htw_far.1, rfl, hmin_id,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms⟩
        · have hnid : c.timers.idle = seq.FAR ∨ now.val < c.timers.idle.val := by
            by_cases h1 : c.timers.idle = seq.FAR
            · exact Or.inl h1
            · right; by_contra hle; exact hid ⟨h1, by omega⟩
          obtain ⟨hb1, hs1_eq⟩ := hid_not hnid
          subst hb1; subst hs1_eq
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, htw_far.1, rfl, hid_min,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms⟩
      obtain ⟨hb1, hs1_st, hs1_owes, hs1_now, hs1_ret, hs1_per, hs1_tw, hs1_ack, hs1_id,
        hs1_send, hs1_recv, hs1_ag, hs1_cg, hs1_rtt, hs1_rcfg, hs1_cc, hs1_ecn, hs1_karn,
        hs1_sack, hs1_rtr, hs1_rep, hs1_reop, hs1_cm, hs1_ao, hs1_rsd, hs1_op, hs1_set,
        hs1_idl, hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os, hs1_ch, hs1_gen, hs1_ends, hs1_bnd,
        hs1_rst, hs1_tbs, hs1_tml, hs1_las, hs1_ls, hs1_tsr, hs1_rc, hs1_sc, hs1_twf,
        hs1_sb, hs1_rb, hs1_ear, hs1_cms⟩ := hs1_facts
      rw [hb1, ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
      rw [TcpLayerTier1.reached_eq_ne_far, bind_ok, hs1_ret]
      obtain ⟨hR1cm, hR1rt, hR1rep, hR1fire, hR1on, hR1cnt⟩ :=
        synR1Row_congr c s1 hs1_cm hs1_rtr hs1_rep hs1_set
      have hR2iff := synR2Due_congr c s1 now hs1_rtr
      have hhold_eq : ((decide (s1.incarnation.send.max = s1.incarnation.send.una) &&
          s1.incarnation.ecn.timer_hold) = true) ↔
          (c.send.max = c.send.una ∧ c.ecn.timer_hold = true) := by
        rw [hs1_send, hs1_ecn]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases hret_due : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val ∧
          ¬ (c.send.max = c.send.una ∧ c.ecn.timer_hold = true)
      · have hret_b : ((c.incarnation.timers.retransmit != seq.FAR) &&
            (c.incarnation.timers.retransmit <= now)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hret_due.1, hret_due.2.1⟩
        have hhold_f : (decide (s1.incarnation.send.max = s1.incarnation.send.una) &&
            s1.incarnation.ecn.timer_hold) = false :=
          Bool.eq_false_iff.mpr (fun h => hret_due.2.2 (hhold_eq.mp h))
        simp only [hret_b, hhold_f, Bool.false_eq_true, ↓reduceIte]
        have hsyn1 : s1.state = .SynSent ∨ s1.state = .SynReceived := by
          rcases hsyn' with h | h
          · exact Or.inl (hs1_st.trans h)
          · exact Or.inr (hs1_st.trans h)
        have huna1 : s1.send.una = s1.send.iss := by
          show s1.incarnation.send.una = s1.incarnation.send.iss
          rw [hs1_send]; exact huna'
        have hrst1 : s1.reset = .None := hs1_rst.trans hrst
        have hval1 : (RttProofs.config s1.rtt_config).Valid := by
          show (RttProofs.config s1.incarnation.rtt_config).Valid
          rw [hs1_rcfg]; exact hvalid
        have hbnd1 : (RttProofs.tcp s1.rtt).Bounded := by
          show (RttProofs.tcp s1.incarnation.rtt).Bounded
          rw [hs1_rtt]; exact hbnd
        have hcg1 : CongestionWf s1.congestion s1.cc.cubic := by
          show CongestionWf s1.incarnation.congestion s1.incarnation.cc.cubic
          rw [hs1_cg, hs1_cc]; exact hcg
        obtain ⟨s2, hs2_call, hs2_r2, hs2_nf, hs2_fl⟩ :=
          retransmit_timeout_syn_spec bR bM eR eM s1 now hsyn1 huna1 hrst1 hval1 hbnd1 hcg1
        rw [hs2_call, bind_ok]
        have hfar_r : seq.reached seq.FAR now = ok false := TcpLayerTier1.reached_far now
        have htimers_none : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
            conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
            conn.Timers.NONE.idle = seq.FAR ∧ conn.Timers.NONE.wake = seq.FAR := by
          simp [conn.Timers.NONE_eq]
        have htail_noop : ∀ (x : conn.Conn B E),
            x.incarnation.timers.ack = seq.FAR → x.incarnation.timers.persist = seq.FAR →
            x.incarnation.timers.wake.val = min x.incarnation.timers.retransmit.val
              (min x.incarnation.timers.persist.val
                (min x.incarnation.timers.time_wait.val
                  (min x.incarnation.timers.ack.val x.incarnation.timers.idle.val))) →
            (do
              let b3 ← seq.reached x.incarnation.timers.ack now
              let (b4, i1) ← if b3 then ok (true, seq.FAR)
                else ok (x.incarnation.ack_owed, x.incarnation.timers.ack)
              let b5 ← seq.reached x.incarnation.timers.persist now
              let i2 ← conn.Conn.unsent bR bM eR eM
                { x with incarnation.ack_owed := b4, incarnation.timers := { x.incarnation.timers with ack := i1 } }
              let (s, b6) ← match x.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false) | conn.State.Listen => ok (conn.State.Listen, false)
                | conn.State.SynSent => ok (conn.State.SynSent, true) | conn.State.SynReceived => ok (conn.State.SynReceived, true)
                | conn.State.Established => ok (conn.State.Established, false) | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false) | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false) | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              let i3 ← if b5 && (((i2 = 0#u64) || (x.incarnation.send.max != x.incarnation.send.una)) || b6)
                then ok seq.FAR else ok x.incarnation.timers.persist
              let t ← conn.Timers.settle { x.incarnation.timers with persist := i3, ack := i1 }
              ok { x with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok x := by
          intro x hx_ack hx_per hx_wake
          rw [hx_ack, hfar_r, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
          rw [hx_per, hfar_r, bind_ok]
          obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM _
          rw [hu, bind_ok]
          apply bind_ok_congr (a := (x.incarnation.state,
            match x.incarnation.state with | .SynSent | .SynReceived => true | _ => false))
          · cases x.incarnation.state <;> rfl
          · simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
            obtain ⟨w0, hw0, hw0_v⟩ := TcpEffect.settle_exists
              { x.incarnation.timers with persist := seq.FAR, ack := seq.FAR }
            rw [hw0, bind_ok]
            have hw0_eq : w0 = x.incarnation.timers.wake := by
              apply UScalar.eq_of_val_eq
              rw [hw0_v, hx_wake]; dsimp only; rw [hx_per, hx_ack]
            have ht_eq : ({ x.incarnation.timers with persist := seq.FAR, ack := seq.FAR, wake := w0 } :
                conn.Timers) = x.incarnation.timers := by
              cases hxt : x.incarnation.timers
              rw [hxt] at hx_ack hx_per hw0_eq
              simp only at hx_ack hx_per hw0_eq
              simp [hx_ack, hx_per, hw0_eq]
            rw [ht_eq]
        by_cases hr2 : SynR2Due c now
        · have hr2s : SynR2Due s1 now := hR2iff.mpr hr2
          obtain ⟨hr2_tw, hr2_lis, hr2_cl⟩ := hs2_r2 hr2s
          have hnone_tail : ∀ (x : conn.Conn B E), x.incarnation.timers = conn.Timers.NONE →
              x.incarnation.timers.wake.val = min x.incarnation.timers.retransmit.val
                (min x.incarnation.timers.persist.val
                  (min x.incarnation.timers.time_wait.val
                    (min x.incarnation.timers.ack.val x.incarnation.timers.idle.val))) := by
            intro x hx; rw [hx]
            simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
              htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2]
          rcases hsyn' with hss | hsr
          · obtain ⟨rs, hrs_ft, hrs_act, hs2_eq⟩ := hr2_cl (Or.inl (hs1_st.trans hss))
            have hs2t : s2.incarnation.timers = conn.Timers.NONE := by rw [hs2_eq]
            have htail : _ = ok s2 := htail_noop s2 (by rw [hs2t]; exact htimers_none.1)
              (by rw [hs2t]; exact htimers_none.2.1) (hnone_tail s2 hs2t)
            refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
              (fun hc => by have h := hss.symm.trans hc; cases h),
              (fun hc => by have h := hss.symm.trans hc; cases h), fun _ => ?_⟩
            rw [hs2_eq]
            obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
            unfold synR1Row; rw [hLS]
            exact ⟨rfl, rfl, rfl, hrst1, rfl, clear_deferred_iw_zero _, hs1_now, hs1_gen, rfl, rfl, rfl,
              hrs_ft, rfl, hrs_act, by rw [hR1rep], rfl, by rw [← hs1_sb], rfl,
              by rw [← hs1_rb], rfl, by rw [← hs1_ear], rfl,
              by rw [← hs1_sack], rfl, congrArg conn.Receiving.edge hs1_recv,
              congrArg conn.Receiving.next hs1_recv, congrArg conn.Settings.ack_delay_ms hs1_set, hs1_ch,
              congrArg conn.Settings.keep_alive_ms hs1_set, congrArg conn.Settings.user_timeout_ms hs1_set,
              hs1_idl, hs1_rcfg⟩
          · by_cases htw_re : c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true
            · have htw_s1 : s1.reopen.from_tw = true ∧ s1.reopen.saved.isSome = true := by
                rw [hs1_reop]; exact htw_re
              obtain ⟨c_tw, hrtw, hpost_tw⟩ := hr2_tw (hs1_st.trans hsr) htw_s1.1 htw_s1.2
              obtain ⟨saved, hsaved⟩ := Option.isSome_iff_exists.mp htw_s1.2
              have hsaved' : (synR1Row s1).reopen.saved = some saved := by
                obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
                unfold synR1Row; rw [hLS]; exact hsaved
              have hs2_timers := post_restore_tw_timers bR bM eR eM (synR1Row s1) c_tw s2 now saved
                hsaved' hrtw hpost_tw
              have htail : _ = ok s2 := htail_noop s2 hs2_timers.1 hs2_timers.2.1 hs2_timers.2.2
              obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
              refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                (fun _ _ _ => ⟨synR1Row s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c_tw, hrtw, hpost_tw⟩),
                (fun _ h _ => absurd htw_re h),
                (fun h => h.elim (fun hc => by have h := hsr.symm.trans hc; cases h)
                  (fun h1 => absurd htw_re h1.1))⟩
              · show (synR1Row s1).now = now
                unfold synR1Row; rw [hLS]; exact hs1_now
              · show (synR1Row s1).owes = true
                unfold synR1Row; rw [hLS]; exact hs1_owes
              · show (synR1Row s1).reopen = c.reopen
                unfold synR1Row; rw [hLS]; exact hs1_reop
              · exact hR1cm
              · show (synR1Row s1).incarnation.send = c.incarnation.send
                unfold synR1Row; rw [hLS]; exact hs1_send
              · show (synR1Row s1).incarnation.recv = c.incarnation.recv
                unfold synR1Row; rw [hLS]; exact hs1_recv
              · exact hR1rt
              · exact hR1rep
            · have htw_s1 : ¬ (s1.reopen.from_tw = true ∧ s1.reopen.saved.isSome = true) := by
                rw [hs1_reop]; exact htw_re
              by_cases hop : c.incarnation.opened = .Passive
              · have hla : arrive.Conn.listen_again bR bM eR eM (synR1Row s1) = ok s2 :=
                  hr2_lis (hs1_st.trans hsr) htw_s1 (hs1_op.trans hop)
                obtain ⟨rs0, row', -, hla_spec, hrow', hm0_z, -, hrs0_ft, hrs0_act⟩ :=
                  listen_again_spec bR bM eR eM (synR1Row s1)
                subst hrow'
                have hs2_eq := ok_inj (hla.symm.trans hla_spec)
                have hs2t : s2.incarnation.timers = conn.Timers.NONE := by rw [hs2_eq]
                have htail : _ = ok s2 := htail_noop s2 (by rw [hs2t]; exact htimers_none.1)
                  (by rw [hs2t]; exact htimers_none.2.1) (hnone_tail s2 hs2t)
                obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
                refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                  (fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_re), (fun _ _ _ => ?_),
                  (fun h => h.elim (fun hc => by have h := hsr.symm.trans hc; cases h)
                    (fun h1 => by have h2 : c.incarnation.opened = .Active := h1.2; rw [hop] at h2; cases h2))⟩
                rw [hs2_eq]
                unfold synR1Row at hm0_z ⊢
                rw [hLS] at hm0_z ⊢
                exact ⟨rfl, hs1_owes, rfl, hrst1, rfl, hm0_z, hs1_now, hs1_gen, hs1_ends, hs1_bnd,
                  rfl, rfl, rfl, hrs0_ft, rfl, hrs0_act, hR1rep, rfl,
                  by rw [← hs1_sb], rfl, by rw [← hs1_rb], rfl, rfl,
                  by rw [← hs1_ear], rfl,
                  congrArg conn.Settings.ack_delay_ms hs1_set, by rw [hs1_ch],
                  congrArg conn.Settings.keep_alive_ms hs1_set,
                  congrArg conn.Settings.user_timeout_ms hs1_set, hs1_idl, hs1_rcfg⟩
              · have hop_act : c.incarnation.opened = .Active := by
                  cases h : c.incarnation.opened
                  · rfl
                  · exact absurd h hop
                obtain ⟨rs, hrs_ft, hrs_act, hs2_eq⟩ :=
                  hr2_cl (Or.inr ⟨htw_s1, hs1_op.trans hop_act⟩)
                have hs2t : s2.incarnation.timers = conn.Timers.NONE := by rw [hs2_eq]
                have htail : _ = ok s2 := htail_noop s2 (by rw [hs2t]; exact htimers_none.1)
                  (by rw [hs2t]; exact htimers_none.2.1) (hnone_tail s2 hs2t)
                refine ⟨s2, .r2Expired ⟨hret_due.1, hret_due.2.1⟩ hret_due.2.2 hr2, htail,
                  (fun _ h1 h2 => absurd ⟨h1, h2⟩ htw_re),
                  (fun _ _ hc => absurd hc hop), fun _ => ?_⟩
                rw [hs2_eq]
                obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
                unfold synR1Row; rw [hLS]
                exact ⟨rfl, rfl, rfl, hrst1, rfl, clear_deferred_iw_zero _, hs1_now, hs1_gen, rfl, rfl, rfl,
                  hrs_ft, rfl, hrs_act, by rw [hR1rep], rfl, by rw [← hs1_sb], rfl,
                  by rw [← hs1_rb], rfl, by rw [← hs1_ear], rfl,
                  by rw [← hs1_sack], rfl, congrArg conn.Receiving.edge hs1_recv,
                  congrArg conn.Receiving.next hs1_recv, congrArg conn.Settings.ack_delay_ms hs1_set, hs1_ch,
                  congrArg conn.Settings.keep_alive_ms hs1_set, congrArg conn.Settings.user_timeout_ms hs1_set,
                  hs1_idl, hs1_rcfg⟩
        · have hr2s : ¬ SynR2Due s1 now := fun h => hr2 (hR2iff.mp h)
          by_cases hfl : c.incarnation.send.max = c.incarnation.send.una
          · have hfl1 : s1.send.max = s1.send.una := by
              show s1.incarnation.send.max = s1.incarnation.send.una
              rw [hs1_send]; exact hfl
            obtain ⟨rtt1, rto, hexp, hbd, hrto_v, _, _, _, _, hIdleAt, hs2_eq⟩ := hs2_nf hr2s hfl1
            obtain ⟨mS, lsS, lcS, hLS, -, -, -⟩ := limitedCleared_facts s1
            have hs2x := hs2_eq
            unfold synR1Row at hs2x
            rw [hLS] at hs2x
            have hst2 : s2.incarnation.state = c.incarnation.state := by rw [hs2x]; exact hs1_st
            let ackDue := ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
            let b4 := if ackDue then true else s2.incarnation.ack_owed
            let i1 := if ackDue then seq.FAR else s2.incarnation.timers.ack
            let perDue := ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
            let i3 := if perDue then seq.FAR else s2.incarnation.timers.persist
            obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
              { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } }
            obtain ⟨w_out, hw_out, hw_out_v⟩ := TcpEffect.settle_exists { s2.incarnation.timers with persist := i3, ack := i1 }
            let c_out : conn.Conn B E :=
              { s2 with
                incarnation.ack_owed := b4,
                incarnation.timers := { s2.incarnation.timers with persist := i3, ack := i1, wake := w_out } }
            refine ⟨c_out, .stayedLive hw_p true ⟨fun _ => hret_due, fun _ => rfl⟩ (fun _ => hr2), ?_, ?_⟩
            · tick_tail
            subst hs2x
            have hdef_nf : (c_out.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
              apply UScalar.eq_of_val_eq
              rw [UScalar.val_and, UScalar.val_and]
              have h := synR1Row_deferred s1
              unfold synR1Row at h
              rw [hLS] at h
              exact h.trans (by rw [hs1_cm])
            have hcms_nf : ColdMaskSound c_out := by
              have h := synR1Row_sound s1 rtt1 c_out.incarnation.timers hs1_cms
              unfold synR1Row at h
              rw [hLS] at h
              exact h
            obtain ⟨ta1, ta2, tp1, tp2⟩ := tail_ack_persist c _ now w_out hs1_ack hs1_ao (Or.inl hs1_per)
            exact ⟨hs1_st, hs1_owes, hs1_now, hs1_gen, hs1_ends, hs1_bnd, hs1_tbs, hs1_tml, hs1_ag, hs1_rst,
              hdef_nf, hcms_nf, hs1_tw, hs1_twf.trans htw_far.2, (hw_out_v.trans (TcpLayerTopTimersRowEmitResidual.min5_perm _ _ _ _ _)), hIdleAt hs1_id,
              congrArg conn.Sending.iss hs1_send, congrArg conn.Sending.una hs1_send,
              congrArg conn.Sending.max hs1_send, congrArg conn.Sending.window hs1_send,
              congrArg conn.Sending.max_window hs1_send, congrArg conn.Sending.wl1 hs1_send,
              congrArg conn.Sending.wl2 hs1_send, hs1_sb, congrArg conn.Sending.fin hs1_send, hs1_recv,
              hs1_las, hs1_ls, hs1_tsr, hs1_rc, hs1_rcfg, hbd,
              (by
                show CongestionWf { s1.incarnation.congestion with recover := s1.incarnation.send.iss }
                  s1.incarnation.cc.cubic
                rw [hs1_cg, hs1_cc, show s1.incarnation.send.iss = c.incarnation.send.iss from
                  congrArg conn.Sending.iss hs1_send]
                unfold CongestionWf
                have hle : c.send.una.val ≤ c.send.max.val := huna_le_max
                rw [huna_eq] at hle
                exact ⟨hcg.1, hiss_lo, Nat.lt_of_le_of_lt hle hmax_hi⟩),
              hs1_set, hs1_op, hs1_reop, congrArg conn.Settings.nagle hs1_set, hs1_idl,
              congrArg conn.Settings.ack_delay_ms hs1_set, congrArg conn.Settings.keep_alive_ms hs1_set,
              congrArg conn.Settings.user_timeout_ms hs1_set, Or.inr rfl, hs1_pu, hs1_pa, hs1_lh, hs1_os,
              congrArg conn.Settings.tos hs1_set, congrArg conn.Settings.hop_limit hs1_set, hs1_ch,
              congrArg conn.Settings.offer_timestamps hs1_set,
              (by show s1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms; rw [hs1_rtr]),
              (by show s1.incarnation.retrans.una_since = c.incarnation.retrans.una_since; rw [hs1_rtr]),
              (by show s1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since; rw [hs1_rtr]),
              (by change s1.incarnation.ecn.enabled = c.incarnation.ecn.enabled; rw [hs1_ecn]),
              (by change s1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed; rw [hs1_ecn]),
              (by show s1.reports.close = c.reports.close; rw [hs1_rep]),
              (by show s1.reports.urgent = c.reports.urgent; rw [hs1_rep]),
              (by show s1.reports.urgent_remaining = c.reports.urgent_remaining; rw [hs1_rep]),
              (by show s1.reports.icmp = c.reports.icmp; rw [hs1_rep]),
              (fun h => by cases h),
              (fun _ => ⟨(by show (core.num.U64.saturating_add now rto).val = _; rw [sat_add_val, hrto_v]),
                (by simpa [hs1_rcfg, hs1_rtt] using hexp), hR1cnt,
                (by
                  show (if synR1Fire s1 = true then true else s1.incarnation.retrans.r1_advised) = _
                  rw [hR1fire, hs1_rtr]),
                (by
                  show (if synR1Fire s1 = true then true else s1.incarnation.retrans.negative_advice_owed) = _
                  rw [hR1fire, hs1_rtr]),
                (by
                  show (if synR1On s1 = true then true else s1.reports.r1) = _
                  rw [hR1on, hs1_rep]),
                (by
                  show (if synR1On s1 = true then true else s1.reports.pending) = _
                  rw [hR1on, hs1_rep]),
                (fun hne => absurd hfl hne),
                (fun _ => ⟨congrArg conn.Sending.next hs1_send, hs1_rsd, hs1_karn, hs1_sack,
                  (by
                    change { s1.incarnation.ecn with reduced_until :=
                      (TcpLayerTier1.waitingFirstReducedUntil s1.incarnation.send true) } = _
                    rw [hs1_ecn, hs1_send]),
                  (by
                    change { s1.incarnation.congestion with recover := s1.incarnation.send.iss } = _
                    rw [hs1_cg, show s1.incarnation.send.iss = c.incarnation.send.iss from
                      congrArg conn.Sending.iss hs1_send]), hs1_cc⟩)⟩),
              ta1, ta2, tp1, tp2⟩
          · have hfl1 : s1.send.max ≠ s1.send.una := by
              intro h
              have h' : s1.incarnation.send.max = s1.incarnation.send.una := h
              rw [hs1_send] at h'; exact hfl h'
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
              f20, f21, f22, f23, f24, f25, f26, f27, f28, f28a, f28b, f28c, f28d, f29, f30, f31, f32,
              f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50,
              f51, f52, f53, f54, f55, f56, f57, f58, f59, f60, f61, f62, f63, f64, f65, f66, f67, f68,
              f69, f70, f71, f72, f73, f74, f75⟩ := hs2_fl hr2s hfl1
            have hst2 : s2.incarnation.state = c.incarnation.state := f1.trans hs1_st
            let ackDue := ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
            let b4 := if ackDue then true else s2.incarnation.ack_owed
            let i1 := if ackDue then seq.FAR else s2.incarnation.timers.ack
            let perDue := ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
            let i3 := if perDue then seq.FAR else s2.incarnation.timers.persist
            obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
              { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } }
            obtain ⟨w_out, hw_out, hw_out_v⟩ := TcpEffect.settle_exists { s2.incarnation.timers with persist := i3, ack := i1 }
            let c_out : conn.Conn B E :=
              { s2 with
                incarnation.ack_owed := b4,
                incarnation.timers := { s2.incarnation.timers with persist := i3, ack := i1, wake := w_out } }
            refine ⟨c_out, .stayedLive hw_p true ⟨fun _ => hret_due, fun _ => rfl⟩ (fun _ => hr2), ?_, ?_⟩
            · tick_tail
            obtain ⟨ta1, ta2, tp1, tp2⟩ := tail_ack_persist c s2 now w_out (f24.trans hs1_ack)
              (f3.trans hs1_ao) (Or.inr f22)
            have hag_on : c.agreed.ecn = .On → s1.agreed.ecn = .On := fun h => by
              show s1.incarnation.agreed.ecn = _; rw [hs1_ag]; exact h
            have hag_off : c.agreed.ecn = .Off → s1.agreed.ecn = .Off := fun h => by
              show s1.incarnation.agreed.ecn = _; rw [hs1_ag]; exact h
            exact ⟨f1.trans hs1_st, f2.trans hs1_owes, f14.trans hs1_now, f49.trans hs1_gen,
              f18.trans hs1_ends, f40.trans hs1_bnd, f19.trans hs1_tbs, f20.trans hs1_tml,
              f21.trans hs1_ag, f41.trans hs1_rst,
              f10.trans (congrArg (· &&& conn.COLD_DEFERRED) hs1_cm), f11, f23.trans hs1_tw,
              (f28d.trans hs1_twf).trans htw_far.2, (hw_out_v.trans (TcpLayerTopTimersRowEmitResidual.min5_perm _ _ _ _ _)),
              (by
                show s2.timers.idle.val = min s2.keep_alive_at.val s2.user_timeout_at.val
                rw [f25, f47, f48]; exact hs1_id),
              (by show s2.send.iss = c.send.iss; rw [f27]; show s1.incarnation.send.iss = c.incarnation.send.iss; rw [hs1_send]),
              (by show s2.send.una = c.send.una; rw [f27]; show s1.incarnation.send.una = c.incarnation.send.una; rw [hs1_send]),
              (by show s2.send.max = c.send.max; rw [f27]; show s1.incarnation.send.max = c.incarnation.send.max; rw [hs1_send]),
              (by show s2.send.window = c.send.window; rw [f27]; show s1.incarnation.send.window = c.incarnation.send.window; rw [hs1_send]),
              (by show s2.send.max_window = c.send.max_window; rw [f27]
                  show s1.incarnation.send.max_window = c.incarnation.send.max_window; rw [hs1_send]),
              (by show s2.send.wl1 = c.send.wl1; rw [f27]; show s1.incarnation.send.wl1 = c.incarnation.send.wl1; rw [hs1_send]),
              (by show s2.send.wl2 = c.send.wl2; rw [f27]; show s1.incarnation.send.wl2 = c.incarnation.send.wl2; rw [hs1_send]),
              f28a.trans hs1_sb,
              (by show s2.send.fin = c.send.fin; rw [f27]; show s1.incarnation.send.fin = c.incarnation.send.fin; rw [hs1_send]),
              f28.trans hs1_recv, f15.trans hs1_las, f16.trans hs1_ls, f9.trans hs1_tsr, f65.trans hs1_rc,
              f35.trans hs1_rcfg, f33,
              (f29
                (by
                  show seq.CYCLE.val < s1.incarnation.send.max.val
                  rw [hs1_send]
                  have hne : c.incarnation.send.max.val ≠ c.incarnation.send.una.val :=
                    fun h => hfl (UScalar.eq_of_val_eq h)
                  have h1 := congrArg UScalar.val huna'
                  have hle' : c.incarnation.send.una.val ≤ c.incarnation.send.max.val := huna_le_max
                  have hlo' : seq.CYCLE.val ≤ c.incarnation.send.iss.val := hiss_lo
                  omega)
                (by
                  show s1.incarnation.send.max.val < seq.LIMIT.val
                  rw [hs1_send]; exact hmax_hi)),
              f66.trans hs1_set, f36.trans hs1_op, f58.trans hs1_reop,
              f5.trans (congrArg conn.Settings.nagle hs1_set), f6.trans hs1_idl,
              f17.trans (congrArg conn.Settings.ack_delay_ms hs1_set),
              f42.trans (congrArg conn.Settings.keep_alive_ms hs1_set),
              f43.trans (congrArg conn.Settings.user_timeout_ms hs1_set),
              Or.inl (f8.trans hs1_ko), f38.trans hs1_pu, f39.trans hs1_pa, f44.trans hs1_lh, f46.trans hs1_os,
              f55.trans (congrArg conn.Settings.tos hs1_set), f56.trans (congrArg conn.Settings.hop_limit hs1_set),
              f57.trans hs1_ch, f67.trans (congrArg conn.Settings.offer_timestamps hs1_set),
              f51.trans (congrArg conn.RetransLimits.r2_syn_ms hs1_rtr),
              f52.trans (congrArg conn.RetransLimits.una_since hs1_rtr),
              f53.trans (congrArg conn.RetransLimits.probe_since hs1_rtr),
              f59.trans (congrArg conn.EcnState.enabled hs1_ecn),
              f60.trans (congrArg conn.EcnState.ece_owed hs1_ecn),
              f68.trans (congrArg conn.Reports.close hs1_rep), f69.trans (congrArg conn.Reports.urgent hs1_rep),
              f70.trans (congrArg conn.Reports.urgent_remaining hs1_rep),
              f71.trans (congrArg conn.Reports.icmp hs1_rep),
              (fun h => by cases h),
              (fun _ => ⟨f26, (by simpa [hs1_rcfg, hs1_rtt] using f34), f50.trans hR1cnt,
                f72.trans (by
                  rw [hR1fire]
                  show (if synR1Fire c = true then true else s1.incarnation.retrans.r1_advised) = _
                  rw [hs1_rtr]),
                f73.trans (by
                  rw [hR1fire]
                  show (if synR1Fire c = true then true else s1.incarnation.retrans.negative_advice_owed) = _
                  rw [hs1_rtr]),
                f74.trans (by
                  rw [hR1on]
                  show (if synR1On c = true then true else s1.reports.r1) = _
                  rw [hs1_rep]),
                f75.trans (by
                  rw [hR1on]
                  show (if synR1On c = true then true else s1.reports.pending) = _
                  rw [hs1_rep]),
                (fun _ => ⟨(by show s2.send.next = c.send.iss; rw [f27]; show s1.incarnation.send.iss = c.incarnation.send.iss; rw [hs1_send]),
                  f7, f54, f64.trans (by rw [hs1_sack]), f61,
                  (fun hon => ⟨(f62 (hag_on hon)).1,
                    (f62 (hag_on hon)).2.trans (congrArg conn.Sending.max hs1_send)⟩),
                  (fun hoff => ⟨(f63 (hag_off hoff)).1.trans (congrArg conn.EcnState.cwr_owed hs1_ecn),
                    (f63 (hag_off hoff)).2.trans (congrArg conn.Sending.max hs1_send)⟩)⟩),
                (fun h => absurd h hfl)⟩),
              ta1, ta2, tp1, tp2⟩
      · have hiff : false = true ↔ c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val ∧
            ¬ (c.send.max = c.send.una ∧ c.ecn.timer_hold = true) :=
          ⟨fun h => (by cases h), fun h => absurd h hret_due⟩
        by_cases hr_b : ((c.incarnation.timers.retransmit != seq.FAR) &&
            (c.incarnation.timers.retransmit <= now)) = true
        · have hr_p : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hr_b; exact ⟨hr_b.1, hr_b.2⟩
          have hhold : c.send.max = c.send.una ∧ c.ecn.timer_hold = true := by
            by_contra hn; exact hret_due ⟨hr_p.1, hr_p.2, hn⟩
          have hhold_t : (decide (s1.incarnation.send.max = s1.incarnation.send.una) &&
              s1.incarnation.ecn.timer_hold) = true := hhold_eq.mpr hhold
          simp only [hr_b, hhold_t, ↓reduceIte]
          rw [TcpLayerTier1.eceDataEnd_read]
          rcases (show s1.incarnation.retrans.first_handoff = .None ∨
              s1.incarnation.retrans.first_handoff = .Deferred by
            cases s1.incarnation.retrans.first_handoff <;> simp) with hmark | hmark
          swap
          · -- A retained first handoff: the hold release restores its deadline and runs
            -- the ordinary retry when that deadline has passed.
            have hpend : c.retrans.first_handoff = .Deferred := by
              show c.incarnation.retrans.first_handoff = _
              rw [← hs1_rtr]; exact hmark
            refine syn_bind_cont2 (P := fun r2 => ∃ ready : conn.Conn B E,
                ready.state = c.state ∧ ready.send = c.send ∧ ready.retrans = c.retrans ∧
                ready.rtt = c.rtt ∧ ready.ecn.timer_hold = false ∧
                ready.timers.retransmit.val = min (c.retrans.retry_since.val + c.rtt.rto.val) seq.FAR.val ∧
                (if ready.timers.retransmit.val ≤ now.val ∧ ready.timers.retransmit.val < seq.FAR.val
                 then output.Conn.retransmit_timeout bR bM eR eM ready now = ok r2 else r2 = ready)) ?_ ?_
            · simp only [hmark, bind_ok, uncurry_apply_pair, ↓reduceIte]
              obtain ⟨rto, hrto, hrto_v⟩ := TcpEffect.rto_ms_exists bR bM eR eM
                ({ s1 with
                  incarnation.retrans.first_handoff := conn.FirstHandoff.Deferred,
                  incarnation.ecn.timer_hold := false } : conn.Conn B E)
              refine syn_bind_cont
                (P := fun d => d = core.num.U64.saturating_add s1.incarnation.retrans.retry_since rto)
                ⟨_, by rw [hrto, bind_ok], rfl⟩ ?_
              rintro d rfl
              let deadline := core.num.U64.saturating_add s1.incarnation.retrans.retry_since rto
              refine syn_bind_cont
                (P := fun due => due = ((deadline != seq.FAR) && (deadline <= now)))
                ⟨_, TcpLayerTier1.reached_eq_ne_far _ _, rfl⟩ ?_
              intro due deadlineDue
              simp only [not_true_eq_false, decide_false, Bool.false_eq_true, Bool.false_or]
              let reduced := if due then TcpLayerTier1.eceDataEnd s1.send else s1.ecn.reduced_until
              have marker : (if due = true then ok (TcpLayerTier1.eceDataEnd s1.send)
                  else ok s1.ecn.reduced_until) = ok reduced := by
                cases due <;> rfl
              rw [marker, bind_ok]
              obtain ⟨m3, hm3, _⟩ := refresh_cold_mask_spec bR bM eR eM
                ({ s1 with
                  incarnation.timers.retransmit := core.num.U64.saturating_add s1.incarnation.retrans.retry_since rto,
                  incarnation.retrans.first_handoff := conn.FirstHandoff.Deferred,
                  incarnation.ecn := { s1.ecn with
                    timer_hold := false, reduced_until := reduced } } : conn.Conn B E)
              refine syn_bind_cont (P := fun r => r = _) ⟨_, hm3, rfl⟩ ?_
              intro ready hready
              have hdue : due = ((ready.incarnation.timers.retransmit != seq.FAR) &&
                  (ready.incarnation.timers.retransmit <= now)) := by
                rw [hready]
                exact deadlineDue
              have rState : ready.state = c.state := by rw [hready]; exact hs1_st
              have rSend : ready.send = c.send := by rw [hready]; exact hs1_send
              have rRetrans : ready.retrans = c.retrans := by
                rw [hready]
                show ({ s1.incarnation.retrans with first_handoff := conn.FirstHandoff.Deferred } :
                  conn.RetransLimits) = c.incarnation.retrans
                rw [← hs1_rtr, ← hmark]
              have rRtt : ready.rtt = c.rtt := by rw [hready]; exact hs1_rtt
              have rHold : ready.ecn.timer_hold = false := by rw [hready]
              have rDeadline : ready.timers.retransmit.val =
                  min (c.retrans.retry_since.val + c.rtt.rto.val) seq.FAR.val := by
                rw [hready]
                show (core.num.U64.saturating_add s1.incarnation.retrans.retry_since rto).val = _
                rw [TcpLayerTopTimersTickRow.u64_sat_add_val, hrto_v]
                show min (s1.incarnation.retrans.retry_since.val + min s1.incarnation.rtt.rto.val seq.FAR.val)
                  seq.FAR.val = min (c.incarnation.retrans.retry_since.val + c.incarnation.rtt.rto.val) seq.FAR.val
                rw [congrArg conn.RetransLimits.retry_since hs1_rtr, hs1_rtt]
                omega
              by_cases hdueP : ready.timers.retransmit.val ≤ now.val ∧
                  ready.timers.retransmit.val < seq.FAR.val
              · have hdt : due = true := by
                  rw [hdue]
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
                  exact ⟨fun e => by rw [e] at hdueP; exact Nat.lt_irrefl _ hdueP.2, hdueP.1⟩
                have hsynR : ready.state = .SynSent ∨ ready.state = .SynReceived := by
                  rw [rState]; exact hsyn
                have hunaR : ready.send.una = ready.send.iss := by rw [rSend]; exact huna_eq
                have hrstR : ready.reset = .None := by rw [hready]; exact hs1_rst.trans hrst
                have hvalR : (RttProofs.config ready.rtt_config).Valid := by
                  rw [hready]
                  show (RttProofs.config s1.incarnation.rtt_config).Valid
                  rw [hs1_rcfg]; exact hvalid
                have hbndR : (RttProofs.tcp ready.rtt).Bounded := by rw [rRtt]; exact hbnd
                have hcgR : CongestionWf ready.congestion ready.cc.cubic := by
                  rw [hready]
                  show CongestionWf s1.incarnation.congestion s1.incarnation.cc.cubic
                  rw [hs1_cg, hs1_cc]; exact hcg
                obtain ⟨r2, hr2, _⟩ := retransmit_timeout_syn_spec bR bM eR eM ready now
                  hsynR hunaR hrstR hvalR hbndR hcgR
                rw [hdt]
                refine ⟨r2, by simp only [↓reduceIte]; exact hr2, ready, rState, rSend, rRetrans, rRtt,
                  rHold, rDeadline, ?_⟩
                simp only [hdueP, and_self, ↓reduceIte]; exact hr2
              · have hdf : due = false := by
                  rw [hdue]
                  cases hb : ((ready.incarnation.timers.retransmit != seq.FAR) &&
                      (ready.incarnation.timers.retransmit <= now))
                  · rfl
                  · exfalso; apply hdueP
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
                    refine ⟨hb.2, ?_⟩
                    have hle : ready.incarnation.timers.retransmit.val ≤ seq.FAR.val := u64_le_far _
                    have hne : ready.incarnation.timers.retransmit.val ≠ seq.FAR.val :=
                      fun e => hb.1 (UScalar.eq_of_val_eq e)
                    show ready.incarnation.timers.retransmit.val < seq.FAR.val
                    omega
                rw [hdf]
                refine ⟨ready, by simp only [Bool.false_eq_true, ↓reduceIte], ready, rState, rSend,
                  rRetrans, rRtt, rHold, rDeadline, ?_⟩
                simp only [hdueP, ↓reduceIte]
            · rintro r2 ⟨ready, f1, f2, f3, f4, f5, f6, f7⟩
              obtain ⟨c', hrun, t1, t2, t3, t4, t5, t6⟩ := tick_tail_exists bR bM eR eM r2 now
              exact ⟨c', .heldDeferredRelease hw_p hr_p hhold hpend, hrun, ready, r2,
                f1, f2, f3, f4, f5, f6, f7, t1, t2, t3, t4, t5, t6⟩
          simp only [hmark, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            TcpLayerTier1.reached_eq_ne_far seq.FAR now, bne_self_eq_false, Bool.false_and, not_false_eq_true, decide_true,
            Bool.true_or]
          obtain ⟨m2, hm2, hm2_def⟩ := refresh_cold_mask_spec bR bM eR eM
            { s1 with
              incarnation.timers := { s1.incarnation.timers with retransmit := seq.FAR },
              incarnation.retrans := { s1.incarnation.retrans with first_handoff := conn.FirstHandoff.None },
              incarnation.ecn := { s1.ecn with timer_hold := false, reduced_until := TcpLayerTier1.eceDataEnd s1.send } }
          have hcms2 := refresh_cold_mask_sound bR bM eR eM
            { s1 with
              incarnation.timers := { s1.incarnation.timers with retransmit := seq.FAR },
              incarnation.retrans := { s1.incarnation.retrans with first_handoff := conn.FirstHandoff.None },
              incarnation.ecn := { s1.ecn with timer_hold := false, reduced_until := TcpLayerTier1.eceDataEnd s1.send } } m2 hm2
          rw [hm2, bind_ok]
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
          set s2 : conn.Conn B E := { ({ s1 with
              incarnation.timers := { s1.incarnation.timers with retransmit := seq.FAR },
              incarnation.retrans := { s1.incarnation.retrans with first_handoff := conn.FirstHandoff.None },
              incarnation.ecn := { s1.ecn with timer_hold := false, reduced_until := TcpLayerTier1.eceDataEnd s1.send } } : conn.Conn B E) with
            incarnation.cold_mask := m2 } with hs2def
          have hs2_rtr : s2.incarnation.retrans = c.incarnation.retrans := by
            show ({ s1.incarnation.retrans with first_handoff := conn.FirstHandoff.None } :
              conn.RetransLimits) = c.incarnation.retrans
            rw [← hs1_rtr, ← hmark]
          have hst2 : s2.incarnation.state = c.incarnation.state := hs1_st
          have hdef2 : (s2.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) :=
            hm2_def.trans (congrArg (· &&& conn.COLD_DEFERRED) hs1_cm)
          have hret_y : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val →
              s2.timers.retransmit = seq.FAR ∧ s2.ecn.timer_hold = false := fun _ => ⟨rfl, rfl⟩
          have hret_n : c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val →
              s2.timers.retransmit = c.timers.retransmit ∧ s2.ecn.timer_hold = c.ecn.timer_hold := by
            intro hbad; rcases hbad with h1 | h2
            · exact absurd h1 hr_p.1
            · have h3 := hr_p.2; omega
          let ackDue := ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          let b4 := if ackDue then true else s2.incarnation.ack_owed
          let i1 := if ackDue then seq.FAR else s2.incarnation.timers.ack
          let perDue := ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
          let i3 := if perDue then seq.FAR else s2.incarnation.timers.persist
          obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
            { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } }
          obtain ⟨w_out, hw_out, hw_out_v⟩ := TcpEffect.settle_exists { s2.incarnation.timers with persist := i3, ack := i1 }
          let c_out : conn.Conn B E :=
            { s2 with
              incarnation.ack_owed := b4,
              incarnation.timers := { s2.incarnation.timers with persist := i3, ack := i1, wake := w_out } }
          refine ⟨c_out, .stayedLive hw_p false hiff (fun h => by cases h), ?_, ?_⟩
          · tick_tail
          obtain ⟨ta1, ta2, tp1, tp2⟩ := tail_ack_persist c s2 now w_out hs1_ack hs1_ao (Or.inl hs1_per)
          exact ⟨hs1_st, hs1_owes, hs1_now, hs1_gen, hs1_ends, hs1_bnd, hs1_tbs, hs1_tml, hs1_ag, hs1_rst,
            hdef2, hcms2, hs1_tw, hs1_twf.trans htw_far.2, (hw_out_v.trans (TcpLayerTopTimersRowEmitResidual.min5_perm _ _ _ _ _)), hs1_id,
            congrArg conn.Sending.iss hs1_send, congrArg conn.Sending.una hs1_send,
            congrArg conn.Sending.max hs1_send, congrArg conn.Sending.window hs1_send,
            congrArg conn.Sending.max_window hs1_send, congrArg conn.Sending.wl1 hs1_send,
            congrArg conn.Sending.wl2 hs1_send, hs1_sb, congrArg conn.Sending.fin hs1_send, hs1_recv,
            hs1_las, hs1_ls, hs1_tsr, hs1_rc, hs1_rcfg, (by show (RttProofs.tcp s1.incarnation.rtt).Bounded; rw [hs1_rtt]; exact hbnd),
            (by
              show CongestionWf s1.incarnation.congestion s1.incarnation.cc.cubic
              rw [hs1_cg, hs1_cc]; exact hcg),
            hs1_set, hs1_op, hs1_reop, congrArg conn.Settings.nagle hs1_set, hs1_idl,
            congrArg conn.Settings.ack_delay_ms hs1_set, congrArg conn.Settings.keep_alive_ms hs1_set,
            congrArg conn.Settings.user_timeout_ms hs1_set, Or.inl hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os,
            congrArg conn.Settings.tos hs1_set, congrArg conn.Settings.hop_limit hs1_set, hs1_ch,
            congrArg conn.Settings.offer_timestamps hs1_set,
            congrArg conn.RetransLimits.r2_syn_ms hs2_rtr, congrArg conn.RetransLimits.una_since hs2_rtr,
            congrArg conn.RetransLimits.probe_since hs2_rtr,
            (by show s1.incarnation.ecn.enabled = c.incarnation.ecn.enabled; rw [hs1_ecn]),
            (by show s1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed; rw [hs1_ecn]),
            congrArg conn.Reports.close hs1_rep, congrArg conn.Reports.urgent hs1_rep,
            congrArg conn.Reports.urgent_remaining hs1_rep, congrArg conn.Reports.icmp hs1_rep,
            (fun _ => ⟨hs1_rtt, hs1_cg, hs1_cc, congrArg conn.Sending.next hs1_send, hs1_rsd, hs1_karn, hs1_sack,
              hs2_rtr, hs1_rep,
              (by show s1.incarnation.ecn.cwr_owed = c.incarnation.ecn.cwr_owed; rw [hs1_ecn]),
              (by rw [ite_eq_left hr_p]; exact congrArg TcpLayerTier1.eceDataEnd hs1_send),
              hret_y, hret_n⟩),
            (fun h => by cases h),
            ta1, ta2, tp1, tp2⟩
        · have hr_f : c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hr_b
            by_cases h1 : c.incarnation.timers.retransmit = seq.FAR
            · exact Or.inl h1
            · right; have hle : ¬ (c.incarnation.timers.retransmit.val ≤ now.val) := hr_b h1
              change now.val < c.incarnation.timers.retransmit.val; omega
          simp only [hr_b, Bool.false_eq_true, ↓reduceIte, bind_ok]
          set s2 : conn.Conn B E := s1 with hs2def
          have hst2 : s2.incarnation.state = c.incarnation.state := hs1_st
          have hcms2 : ColdMaskSound s2 := hs1_cms
          have hdef2 : (s2.cold_mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) :=
            congrArg (· &&& conn.COLD_DEFERRED) hs1_cm
          have hret_y : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val →
              s2.timers.retransmit = seq.FAR ∧ s2.ecn.timer_hold = false := by
            intro hbad; rcases hr_f with h1 | h2
            · exact absurd h1 hbad.1
            · have h3 := hbad.2; omega
          have hret_n : c.timers.retransmit = seq.FAR ∨ now.val < c.timers.retransmit.val →
              s2.timers.retransmit = c.timers.retransmit ∧ s2.ecn.timer_hold = c.ecn.timer_hold :=
            fun _ => ⟨hs1_ret, congrArg conn.EcnState.timer_hold hs1_ecn⟩
          let ackDue := ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          let b4 := if ackDue then true else s2.incarnation.ack_owed
          let i1 := if ackDue then seq.FAR else s2.incarnation.timers.ack
          let perDue := ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
          let i3 := if perDue then seq.FAR else s2.incarnation.timers.persist
          obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM
            { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } }
          obtain ⟨w_out, hw_out, hw_out_v⟩ := TcpEffect.settle_exists { s2.incarnation.timers with persist := i3, ack := i1 }
          let c_out : conn.Conn B E :=
            { s2 with
              incarnation.ack_owed := b4,
              incarnation.timers := { s2.incarnation.timers with persist := i3, ack := i1, wake := w_out } }
          refine ⟨c_out, .stayedLive hw_p false hiff (fun h => by cases h), ?_, ?_⟩
          · tick_tail
          obtain ⟨ta1, ta2, tp1, tp2⟩ := tail_ack_persist c s2 now w_out hs1_ack hs1_ao (Or.inl hs1_per)
          exact ⟨hs1_st, hs1_owes, hs1_now, hs1_gen, hs1_ends, hs1_bnd, hs1_tbs, hs1_tml, hs1_ag, hs1_rst,
            hdef2, hcms2, hs1_tw, hs1_twf.trans htw_far.2, (hw_out_v.trans (TcpLayerTopTimersRowEmitResidual.min5_perm _ _ _ _ _)), hs1_id,
            congrArg conn.Sending.iss hs1_send, congrArg conn.Sending.una hs1_send,
            congrArg conn.Sending.max hs1_send, congrArg conn.Sending.window hs1_send,
            congrArg conn.Sending.max_window hs1_send, congrArg conn.Sending.wl1 hs1_send,
            congrArg conn.Sending.wl2 hs1_send, hs1_sb, congrArg conn.Sending.fin hs1_send, hs1_recv,
            hs1_las, hs1_ls, hs1_tsr, hs1_rc, hs1_rcfg, (by show (RttProofs.tcp s1.incarnation.rtt).Bounded; rw [hs1_rtt]; exact hbnd),
            (by
              show CongestionWf s1.incarnation.congestion s1.incarnation.cc.cubic
              rw [hs1_cg, hs1_cc]; exact hcg),
            hs1_set, hs1_op, hs1_reop, congrArg conn.Settings.nagle hs1_set, hs1_idl,
            congrArg conn.Settings.ack_delay_ms hs1_set, congrArg conn.Settings.keep_alive_ms hs1_set,
            congrArg conn.Settings.user_timeout_ms hs1_set, Or.inl hs1_ko, hs1_pu, hs1_pa, hs1_lh, hs1_os,
            congrArg conn.Settings.tos hs1_set, congrArg conn.Settings.hop_limit hs1_set, hs1_ch,
            congrArg conn.Settings.offer_timestamps hs1_set,
            congrArg conn.RetransLimits.r2_syn_ms hs1_rtr, congrArg conn.RetransLimits.una_since hs1_rtr,
            congrArg conn.RetransLimits.probe_since hs1_rtr,
            (by show s1.incarnation.ecn.enabled = c.incarnation.ecn.enabled; rw [hs1_ecn]),
            (by show s1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed; rw [hs1_ecn]),
            congrArg conn.Reports.close hs1_rep, congrArg conn.Reports.urgent hs1_rep,
            congrArg conn.Reports.urgent_remaining hs1_rep, congrArg conn.Reports.icmp hs1_rep,
            (fun _ => ⟨hs1_rtt, hs1_cg, hs1_cc, congrArg conn.Sending.next hs1_send, hs1_rsd, hs1_karn, hs1_sack,
              hs1_rtr, hs1_rep,
              (by show s1.incarnation.ecn.cwr_owed = c.incarnation.ecn.cwr_owed; rw [hs1_ecn]),
              (by
                rw [ite_eq_right (fun hit => hr_f.elim (fun far => hit.1 far) (fun future => (Nat.not_le_of_lt future) hit.2))]
                exact congrArg conn.EcnState.reduced_until hs1_ecn),
              hret_y, hret_n⟩),
            (fun h => by cases h),
            ta1, ta2, tp1, tp2⟩
  · have hw_f : c.timers.wake = seq.FAR ∨ now.val < c.timers.wake.val := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hw
      by_cases h1 : c.timers.wake = seq.FAR
      · exact Or.inl h1
      · right; have hle : ¬ (c.timers.wake.val ≤ now.val) := hw h1; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    exact ⟨{ c with now := now }, .noTimerDue hw_f, rfl, rfl⟩

end TcpLayerTopHandshakeTickSpecs
