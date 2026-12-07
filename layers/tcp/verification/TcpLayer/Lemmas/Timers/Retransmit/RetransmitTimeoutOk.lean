import FictionetLayerTcp
import RttProofs
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Ring.Clear

/-! # The retransmission timeout always answers

`retransmit_timeout_ok`: on a row whose RTT configuration is valid, whose
RTT state is bounded and whose MSS fits 16 bits, `Conn::retransmit_timeout`
returns a row. It builds the outcome the row takes with
`retransmit_timeout_effect`, so the readers that only need a result take it
from here and read it with `cases` on the run.

`backoff_waiting_first_ok` is the same fact for `backoff_waiting_first`,
which the `waitingFirst` outcome calls.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRetransmitTimeoutOk

open TcpLayerRetransmitTimeout

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `backoff_waiting_first` returns a row when the RTT configuration is valid
and the RTT state bounded. -/
theorem backoff_waiting_first_ok (x : conn.Conn B E) (now : U64) (syn : Bool)
    (valid : (RttProofs.config x.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp x.incarnation.rtt).Bounded) :
    ∃ r, output.Conn.backoff_waiting_first iR iM eR eM x now syn = ok r := by
  obtain ⟨t, expire, -⟩ := TcpLayerScoreboard.ok_of_spec
    (RttProofs.tcp_expire_spec x.incarnation.rtt_config x.incarnation.rtt syn valid bounded)
  unfold output.Conn.backoff_waiting_first
  rw [TcpLayerTier1.waiting_first_ecn_read, bind_ok, expire, bind_ok]
  obtain ⟨rto, rtoRun, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM
    { x with
      incarnation := { x.incarnation with
        congestion := { x.incarnation.congestion with recover := x.incarnation.send.una }
        rtt := t
        ecn := { x.incarnation.ecn with
          reduced_until := TcpLayerTier1.waitingFirstReducedUntil x.incarnation.send syn } } }
  rw [rtoRun, bind_ok]
  simp only [lift, bind_ok]
  rw [TcpLayerIdleOn.idle_on_eq, bind_ok]
  split
  · exact TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok iR iM eR eM _ now
  · exact ⟨_, rfl⟩

/-- `retransmit_timeout` returns a row when the RTT configuration is valid, the
RTT state bounded and the MSS fits 16 bits. -/
theorem retransmit_timeout_ok (row : conn.Conn B E) (now : U64)
    (valid : (RttProofs.config row.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ r, output.Conn.retransmit_timeout iR iM eR eM row now = ok r := by
  have ofRun : ∀ r, RetransmitTimeoutRun iR iM eR eM row now r →
      ∃ r, output.Conn.retransmit_timeout iR iM eR eM row now = ok r :=
    fun r run => ⟨r, (retransmit_timeout_effect iR iM eR eM row now r).mpr run⟩
  let c := TcpLayerTopTimersTickRto.clearLimitedTransmit row
  have clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM row
  obtain ⟨el, elapsed, -⟩ := TcpLayerTier1.sub0_eq now (since c)
  have hasSaved := TcpLayerTier1.reopen_has_saved_eq c.reopen
  have back := TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM (advised c)
  cases r2 : r2Due c el with
  | false =>
    by_cases waiting : c.incarnation.send.max = c.incarnation.send.una
    · obtain ⟨r, backoff⟩ := backoff_waiting_first_ok iR iM eR eM (advised c) now (synUnacked c)
        valid bounded
      exact ofRun r (.waitingFirst clear elapsed r2 waiting backoff)
    · obtain ⟨st, en, marks⟩ : ∃ st en, LossMarks c st en := by
        by_cases fast : c.incarnation.congestion.recovery = .Fast
        · obtain ⟨w, span, -⟩ :=
            TcpEffect.max64_exists c.incarnation.send_cold.loss_flight 1#u64
          exact ⟨_, _, .fast fast span⟩
        · exact ⟨_, _, .kept fast⟩
      have beyondProbe := TcpLayerTier1.flight_beyond_probe_ok (probed c st en)
      obtain ⟨cg, cwr, cc, cut⟩ : ∃ cg cwr cc,
          Cut c (TcpLayerTier1.flightBeyondProbe (probed c st en)) cg cwr cc := by
        cases probing : probeOnly c (TcpLayerTier1.flightBeyondProbe (probed c st en)) with
        | true =>
          obtain ⟨recover, below, -⟩ :=
            TcpLayerTopTimersTickRow.seq_sub0_spec c.incarnation.send.max 1#u64
          exact ⟨_, _, _, .probe probing below⟩
        | false =>
          obtain ⟨fl, flight, -⟩ := TcpLayerTopTimersTickRto.congestion_flight_spec
            c.incarnation.send.una c.incarnation.send.max
          cases algorithm : c.settings.algorithm with
          | Reno =>
            obtain ⟨cg, timeout, -⟩ := TcpLayerTopTimersTickRto.congestion_timeout_spec
              c.incarnation.congestion fl c.incarnation.send.max (unaResent c) mss
            exact ⟨_, _, _, .reno probing algorithm flight timeout⟩
          | Cubic =>
            obtain ⟨cg, cb, timeout, -⟩ := TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec
              c.incarnation.congestion c.incarnation.cc.cubic fl c.incarnation.send.max (unaResent c) mss
            exact ⟨_, _, _, .cubic probing algorithm flight timeout⟩
      obtain ⟨sa, sackedClear⟩ : ∃ sa, assemble.Runs.clear eR eM c.sacked = ok sa :=
        ⟨{ c.sacked with len := 0#usize, dropped := 0#u64 }, TcpEffect.runs_clear_eq _ _ _⟩
      obtain ⟨mask, refresh, -⟩ :=
        TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM (cutRow c sa st en cg cwr cc)
      let x : conn.Conn B E := { cutRow c sa st en cg cwr cc with incarnation.cold_mask := mask }
      obtain ⟨t, expire, -⟩ := TcpLayerScoreboard.ok_of_spec
        (RttProofs.tcp_expire_spec x.incarnation.rtt_config x.incarnation.rtt (synUnacked c)
          valid bounded)
      obtain ⟨un, unsent, -⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec iR iM eR eM (rewound c x t)
      obtain ⟨rto, rtoMs, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM (armed c x t un)
      exact ofRun _ (.retransmit clear elapsed r2 waiting sackedClear marks beyondProbe cut refresh
        expire unsent rtoMs)
  | true =>
    by_cases restored : ((TcpLayerStateRead.synReceived c.incarnation.state && c.reopen.from_tw) &&
        c.reopen.saved.isSome) = true
    · simp only [Bool.and_eq_true] at restored
      obtain ⟨⟨received, fromTw⟩, present⟩ := restored
      obtain ⟨saved, hsaved⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨mask, restoreRun, -⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM (advised c) saved hsaved
      obtain ⟨r, restore, -⟩ := TcpLayerTopTimersTickRto.restore_time_wait_at_spec iR iM eR eM
        (advised c) _ now saved hsaved restoreRun
      exact ofRun r (.timeWait clear elapsed r2 (TcpLayerStateRead.synReceived_of received) fromTw
        (hasSaved.trans (congrArg ok present)) restore)
    · have notRestored := Bool.eq_false_iff.mpr restored
      by_cases goes : (TcpLayerStateRead.synReceived c.incarnation.state &&
          TcpLayerReturnsToListen.returnsToListen (advised c)) = true
      · simp only [Bool.and_eq_true] at goes
        obtain ⟨received, backs⟩ := goes
        obtain ⟨_, r, -, listen, -⟩ :=
          TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM (advised c)
        rw [received, Bool.true_and] at notRestored
        exact ofRun r (.listen clear elapsed r2 (TcpLayerStateRead.synReceived_of received) hasSaved
          notRestored (back.trans (congrArg ok backs)) listen)
      · obtain ⟨_, r, -, closeRun, -⟩ := TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM
          (aborted (advised c)
            { c.send_buffer with start := 0#usize, len := 0#usize }
            { c.recv_buffer with start := 0#usize, len := 0#usize }
            { c.early with len := 0#usize, dropped := 0#u64 }
            { c.sacked with len := 0#usize, dropped := 0#u64 })
        exact ofRun r (.close clear elapsed r2 hasSaved notRestored back (Bool.eq_false_iff.mpr goes)
          (TcpEffect.ring_clear_eq _ _ _) (TcpEffect.ring_clear_eq _ _ _)
          (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) closeRun)

end TcpLayerRetransmitTimeoutOk
