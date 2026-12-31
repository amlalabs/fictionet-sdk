import TcpLayer.Lemmas.Late.WaitingRow
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Stream.ProbeR2Reached
import TcpLayer.Lemmas.Stream.StoppedProbe

/-! # When the timer of a stopped probe runs out

R2 stops a probe that the row owes, or that the layer below put off. The row then waits for the timer that ran out for
it: the persist timer once a probe went, and the retransmission timer before (RFC 9293 sections 3.8.3 (c) and
3.8.6.1). Until then the log has R2 reached for the probes (`stopped_until_timer`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- **The row of a stopped probe waits for a timer that ran out for it, and R2 is reached in the log.** -/
theorem stopped_until_timer (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (waits : WaitsClosed inc.agreed (entries inc.log))
    (timed : ProbesTimed row inc.agreed (entries inc.log)) (stopped : ProbeStopped row row.now) :
    ∃ again, (again = row.timers.persist ∨ again = row.timers.retransmit) ∧
      AgainBy inc.agreed (entries inc.log) again ∧ ∀ t, row.now.val ≤ t →
        windowProbesAnswered inc.agreed (entries inc.log) = false ∧
          ∃ r2, (windowThresholds tcpEndpointConfig (entries inc.log)).2 = some r2 ∧
            windowProbesReached inc.agreed (entries inc.log) t r2 = true := by
  have matched := active.2.2.2
  have wf := (rows.slot_wf i row active.1).connected four
  have rested : RestedWith true inc.agreed (entries inc.log) := ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2⟩
  obtain ⟨past, all, -⟩ := TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp waits.1.1).2 waits.1.2.1
  have probing : TcpEffect.probing row = true := TcpEffect.probing_iff_waits.mpr
    ⟨of_decide_eq_true ((regime matched four wf open_ past).symm.trans waits.2), all.symm, past,
      (waits_open rel rows active four waits.1).1⟩
  have sync := matched.window_probe_sync
  obtain ⟨again, timer, by_⟩ : ∃ again, (again = row.timers.persist ∨ again = row.timers.retransmit) ∧
      AgainBy inc.agreed (entries inc.log) again :=
    (timed.stopped_again (sync.asks four open_) (sync.stall four open_ rested.shut) stopped probing).elim
      (fun probed => ⟨_, .inl rfl, probed.2⟩) fun put_off => ⟨_, .inr rfl, put_off.2⟩
  exact ⟨again, timer, by_, fun t later =>
    TcpLayerTopStreamProbe.probe_r2_reached_of_blocked stopped.2 matched four open_ probing wf.probe_since later⟩

end TcpLayerLate
