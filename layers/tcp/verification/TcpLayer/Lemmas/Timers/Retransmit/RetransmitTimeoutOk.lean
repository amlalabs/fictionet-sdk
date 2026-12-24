import FictionetLayerTcp
import RttProofs
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Output.BackoffWaitingFirst
import Library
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
  obtain ⟨rto, rtoRun, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM
    (TcpEffect.backoffPreRto x syn t)
  let armed := TcpEffect.backoffArmed x now syn t rto
  have ofRun : ∀ r, TcpEffect.BackoffWaitingFirstRun iR iM eR eM x now syn r →
      ∃ r, output.Conn.backoff_waiting_first iR iM eR eM x now syn = ok r :=
    fun r run => ⟨r, (TcpEffect.backoff_waiting_first_effect iR iM eR eM x now syn r).mpr run⟩
  have idleRun := TcpLayerIdleOn.idle_on_eq iR iM eR eM armed
  cases idle : TcpLayerIdleOn.idleOn armed with
  | false =>
    exact ofRun _ (.idle_off expire rtoRun (idleRun.trans (congrArg ok idle)))
  | true =>
    have active := idleRun.trans (congrArg ok idle)
    obtain ⟨r, tail⟩ := TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok iR iM eR eM armed now
    obtain ⟨row, arm, tail⟩ := Library.bind_ok_inv tail
    obtain ⟨due, reached, tail⟩ := Library.bind_ok_inv tail
    cases due with
    | false =>
      change ok row = ok r at tail
      obtain rfl := Library.ok_inj tail
      exact ofRun row (.idle_quiet expire rtoRun active arm reached)
    | true =>
      change (do
        let last ← alive.Conn.owe_keep_alive iR iM eR eM row now
        alive.Conn.arm_idle iR iM eR eM last) = ok r at tail
      obtain ⟨owed, owe, rearm⟩ := Library.bind_ok_inv tail
      exact ofRun r (.idle_keep_alive expire rtoRun active arm reached owe rearm)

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
  let c := TcpLayerTopTimersTickRto.clearLimitedTransmit (retransmitCancelled row)
  have clear : conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) = ok c :=
    conn.Conn.clear_limited_transmit_eq iR iM eR eM (retransmitCancelled row)
  obtain ⟨el, elapsed, -⟩ := TcpLayerTier1.sub0_eq now (since c)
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
      obtain ⟨cg, cwr, red, cc, cut⟩ : ∃ cg cwr red cc,
          Cut c (TcpLayerTier1.flightBeyondProbe (probed c st en)) cg cwr red cc := by
        cases probing : probeOnly c (TcpLayerTier1.flightBeyondProbe (probed c st en)) with
        | true =>
          obtain ⟨recover, below, -⟩ :=
            TcpLayerTopTimersTickRow.seq_sub0_spec c.incarnation.send.max 1#u64
          exact ⟨_, _, _, _, .probe probing below⟩
        | false =>
          obtain ⟨fl, flight, -⟩ := TcpLayerTopTimersTickRto.congestion_flight_spec
            c.incarnation.send.una c.incarnation.send.max
          cases algorithm : c.settings.algorithm with
          | Reno =>
            obtain ⟨cg, timeout, -⟩ := TcpLayerTopTimersTickRto.congestion_timeout_spec
              c.incarnation.congestion fl c.incarnation.send.max (unaResent c) mss
            exact ⟨_, _, _, _, .reno probing algorithm flight timeout⟩
          | Cubic =>
            obtain ⟨cg, cb, timeout, -⟩ := TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec
              c.incarnation.congestion c.incarnation.cc.cubic fl c.incarnation.send.max (unaResent c) mss
            exact ⟨_, _, _, _, .cubic probing algorithm flight timeout⟩
      obtain ⟨sa, sackedClear⟩ : ∃ sa, assemble.Runs.clear eR eM c.sacked = ok sa :=
        ⟨{ c.sacked with len := 0#usize, dropped := 0#u64 }, TcpEffect.runs_clear_eq _ _ _⟩
      obtain ⟨mask, refresh, -⟩ :=
        TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM (cutRow c sa st en cg cwr red cc)
      let x : conn.Conn B E := { cutRow c sa st en cg cwr red cc with incarnation.cold_mask := mask }
      obtain ⟨t, expire, -⟩ := TcpLayerScoreboard.ok_of_spec
        (RttProofs.tcp_expire_spec x.incarnation.rtt_config x.incarnation.rtt (synUnacked c)
          valid bounded)
      obtain ⟨un, unsent, -⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec iR iM eR eM (rewound c x t)
      obtain ⟨rto, rtoMs, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM (armed c x t un)
      let y := rearmed c x t un now rto
      by_cases hr : (TcpEffect.halfOpenPassive y && TcpLayerIdleOn.idleOn y) = true
      · exact ofRun _ (.retransmit clear elapsed r2 waiting sackedClear marks beyondProbe cut refresh
          expire unsent rtoMs (.arm hr (TcpEffect.arm_idle_eq iR iM eR eM (TcpEffect.marked false y))))
      · exact ofRun _ (.retransmit clear elapsed r2 waiting sackedClear marks beyondProbe cut refresh
          expire unsent rtoMs (.keep (Bool.eq_false_iff.mpr hr)))
  | true =>
    by_cases goes : (TcpLayerStateRead.synReceived c.incarnation.state &&
        TcpLayerReturnsToListen.returnsToListen (advised c)) = true
    · simp only [Bool.and_eq_true] at goes
      obtain ⟨received, backs⟩ := goes
      have listen := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM
        (advised c) _).mpr (.mk (TcpEffect.listen_again_eq iR iM eR eM (advised c)))
      exact ofRun _ (.listen clear elapsed r2 (TcpLayerStateRead.synReceived_of received)
        (back.trans (congrArg ok backs)) listen)
    · have closeRun := TcpEffect.close_row_eq iR iM eR eM
        (aborted (advised c)
          { c.send_buffer with start := 0#usize, len := 0#usize }
          { c.early with len := 0#usize, dropped := 0#u64 }
          { c.sacked with len := 0#usize, dropped := 0#u64 })
      exact ofRun _ (.close clear elapsed r2 back (Bool.eq_false_iff.mpr goes)
        (TcpEffect.ring_clear_eq _ _ _)
        (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) closeRun)

end TcpLayerRetransmitTimeoutOk
