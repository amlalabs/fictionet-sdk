import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep

/-! # The persist timer over the back-off of a segment that was put off

The retry doubles the RTO, and with it the time of the first probe. The persist timer stops with nothing left to send,
stays, or goes to that time (`WaitingRowFields.timers_persist_cases`). Each keeps what the row waits for. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRtoRmiLog (append_backoff_eq wholeRto_backoff)

set_option autoImplicit false

namespace TcpLayerTopTimersTickDeferredReceipt

/-- The retransmission timer that ran out for a probe that was put off starts again for one timeout. -/
theorem againBy_backoff {a : Agreed} {log : List (Entry Msg)} {t : Nat} {advice report : Bool} {timer : U64} {rto : Nat}
    (waits : windowWaits a log = true) (put : probePutOff a log = true) (soon : timer.val ≤ t + rto)
    (whole : (rto : Rat) ≤ TcpLayerRtoWhole.wholeRto HostCalls.tcpEndpointConfig.rto a
      (log ++ rtoBackoffEntries t none false advice report)) :
    AgainBy a (log ++ rtoBackoffEntries t none false advice report) timer := by
  rw [wholeRto_backoff] at whole
  rw [append_backoff_eq, List.append_assoc]
  refine ⟨log.length, t, by simpa using waits, by simp [probeTimedOut, put], ?_⟩
  rw [List.take_length_add_append]
  have soon : (timer.val : Rat) ≤ t + rto := by exact_mod_cast soon
  exact soon.trans (by simpa using whole)

namespace WaitingRowFields

variable {Bf Rn : Type} {row rowI row1 marked : conn.Conn Bf Rn} {rtt : fictionet_core.rtt.Tcp} {deadline now : U64}

theorem persist_floor (fields : WaitingRowFields row rowI row1 marked rtt deadline now)
    (floor : row.timers.persist ≠ seq.FAR → ∃ arm, arm ≤ row.now.val ∧ min (arm + 1) seq.FAR.val ≤ row.timers.persist.val)
    (later : row.now.val ≤ now.val) (since : row.retrans.una_since.val ≤ row.now.val)
    (una_since : row1.retrans.una_since = row.retrans.una_since) (rto : 1 ≤ rtt.rto.val)
    (runs : row1.timers.persist ≠ seq.FAR) :
    ∃ arm, arm ≤ row1.now.val ∧ min (arm + 1) seq.FAR.val ≤ row1.timers.persist.val := by
  rw [fields.now]
  rcases fields.timers_persist_cases with ⟨far, _⟩ | same | ⟨at_, first⟩
  · exact absurd far runs
  · obtain ⟨arm, before, le⟩ := floor (same ▸ runs)
    exact ⟨arm, before.trans later, same ▸ le⟩
  · exact ⟨_, una_since ▸ since.trans later,
      at_ ▸ TcpEffect.probeAt_after (fields.probe_ms.trans first.unprobed) (by rw [← fields.rtt] at rto; exact rto)⟩

theorem persist_wake {clock : U64} (fields : WaitingRowFields row rowI row1 marked rtt deadline now)
    (wake : PersistWake clock row) : PersistWake clock row1 := by
  rcases fields.timers_persist_cases with ⟨far, _⟩ | same | ⟨-, first⟩
  · exact fun runs => absurd far runs
  · exact wake.of_frame same fields.send (by rw [fields.send_buffer])
  · refine fun _ => .inl ?_
    have ⟨_, idle, _, waits⟩ := TcpEffect.probing_iff_waits.mp first.probing
    exact ⟨by rw [fields.send]; exact idle, waits.of_frame (by rw [fields.send_buffer]) (congrArg (·.una) fields.send)
      (congrArg (·.next) fields.send) (congrArg (·.fin) fields.send)⟩

/-- `stopped`, `shut` and `begun`: the log agrees with the row on what waits and on a closed window. `again`: the timer
that ran out for a probe is set for one timeout from now. -/
theorem window_waits {a : Agreed} {log es : List (Entry Msg)}
    (fields : WaitingRowFields row rowI row1 marked rtt deadline now) (kept : WindowWaits row a log)
    (quiet : ∀ e ∈ es, WaitQuiet e) (dated : ∀ e ∈ es, row.retrans.una_since.val ≤ e.time)
    (later : row.now.val ≤ now.val) (since : row.retrans.una_since.val ≤ row.now.val)
    (una_since : row1.retrans.una_since = row.retrans.una_since)
    (reached : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (bound : row.rtt.rto.val ≤ 60000) (doubled : rtt.rto.val = min 60000 (2 * row.rtt.rto.val))
    (dead : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val)
    (unprobed : row.retrans.probe_ms = 0#u64) (stopped : TcpLayerNothingLeft.Stopped row → ¬ DataWaits a log)
    (shut : RestedWith false a log → row.send.window ≠ 0#u64)
    (begun : RestedWith true a log → row.retrans.probe_since ≠ seq.FAR → DataWaits a log)
    (again : WaitsClosed a log → CountsPutOff row1 → AgainBy a (log ++ es) row1.timers.retransmit) :
    WindowWaits row1 a (log ++ es) := by
  have segments : ∀ e ∈ es, NoSegment e := fun e inside => (quiet e inside).noSegment
  have counted : row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := congrArg (·.ts_bytes_at) fields.send_cold
  have now_ : row.now.val ≤ row1.now.val := by rw [fields.now]; exact later
  have began (rested : RestedWith true a log) (counts : CountsPutOff row1) : DataWaits a log :=
    begun rested (fields.probe_since ▸ counts.2.1)
  rcases fields.timers_persist_cases with ⟨far, off⟩ | rest
  · have none_ : ¬ DataWaits a log := stopped (by
      simpa only [TcpLayerNothingLeft.Stopped, TcpLayerTopTimersWaits.Waits, TcpEffect.finUnsent, fields.state, fields.send,
        fields.send_buffer] using off)
    exact (kept.unwaited none_ una_since counted now_ fields.first_handoff fields.retry_since (fields.state.trans ·)
      (.inl far) fields.probe_ms fields.probe_owed (fields.state.symm.trans ·)
      (fun rested counts => absurd (began rested counts) none_)).quiet quiet (by rw [una_since]; exact dated)
  let still : conn.Conn Bf Rn := { row1 with incarnation.timers := { row1.timers with persist := row.timers.persist } }
  have grown : still.incarnation.rtt.rto.val = min 60000 (2 * row.rtt.rto.val) :=
    (congrArg (·.rto.val) fields.rtt).trans doubled
  have before : (TcpEffect.rtoMs row).val = row.rtt.rto.val := TcpEffect.rtoMs_val_of_bounded row bound
  have after := (TcpEffect.rtoMs_val_of_bounded still (grown.trans_le (min_le_left _ _))).trans grown
  have next : WholeRtoAt still row.now.val still.timers.retransmit := by
    refine .of_since (since := now) later ?_
    rw [Library.u64_saturating_add_val, after, show still.timers.retransmit = _ from fields.timers_retransmit, dead, doubled,
      seq.FAR_val_max]
    exact (Nat.min_comm _ _).le
  have waits : WindowWaits still a (log ++ es) :=
    kept.owing fields.owes segments dated
      (fun waiting timed => timed.backed_off (probesSince_append segments) (.inl fields.owes) ⟨reached.1.trans_eq (congrArg UScalar.val fields.now).symm, reached.2⟩
        now_ (by omega) (by omega) since next unprobed
        (fun counts => ⟨congrArg (·.timer_hold) fields.ecn, again waiting counts⟩) una_since rfl fields.probe_ms
        fields.probe_owed)
      now_ una_since
      (fun held => .inr (held.2.trans (reached.1.trans_eq (congrArg UScalar.val fields.now).symm))) rfl fields.probe_ms
      fields.probe_owed fields.first_handoff fields.retry_since counted (fields.state.trans ·) (fields.state.symm.trans ·)
      (fun rested none_ counts => absurd (began rested counts) none_)
  rcases rest with same | ⟨at_, first⟩
  · have back : still = row1 := congrArg
      (fun persist => { row1 with incarnation.timers := { row1.timers with persist } }) same.symm
    exact back ▸ waits
  · have unprobed := fields.probe_ms.trans unprobed
    have early := waits.early (wake := row1.timers.wake) unprobed first.runs
      (by rw [show still.retrans.una_since = _ from una_since]; exact since.trans now_)
      fun rested => shut (rested.of_append segments) (TcpEffect.probing_iff.mp first.probing).1
    have probe : TcpEffect.probeAt still = row1.timers.persist :=
      ((TcpEffect.probeAt_of_unprobed (row := still) unprobed).trans
        (TcpEffect.probeAt_of_unprobed (row := row1) unprobed).symm).trans at_.symm
    rw [probe] at early
    exact early

end WaitingRowFields

end TcpLayerTopTimersTickDeferredReceipt
