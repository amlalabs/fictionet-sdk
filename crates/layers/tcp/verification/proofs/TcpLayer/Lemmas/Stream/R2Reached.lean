import TcpLayer.Inv.TopInv.SynAckHeld
import TcpLayer.Lemmas.Row.Reads.ProbeClockAtIss
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk

/-! # When the row's R2 has passed, the log's R2 is reached

`R2Blocked` is the row's word for it. The log has it for the segment at SND.UNA, with no answer to a window probe
(RFC 9293 sections 3.8.3 (c) and 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerTopStreamR2

variable {deviceMtu : U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}

theorem r2_reached_of_blocked (held : R2Blocked row now) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc) (four : HasFourTuple row.state)
    (order : row.send.iss.val ≤ row.send.una.val) (flight : row.send.una.val < row.send.max.val)
    (limit : row.retrans.r2_syn_ms = conn.r2SynMs) (times : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    {t : Nat} (later : now.val ≤ t) :
    (∃ r2, (thresholds tcpEndpointConfig inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 = some r2 ∧
      reached inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) t r2 = true) ∧
      probesAnswered inc.agreed inc.proto = false := by
  obtain ⟨unanswered, started, finite, elapsed, enough⟩ := held
  have open_ : row.state ≠ .TimeWait := fun over => flight.ne (congrArg UScalar.val (matched.tw_una_max over))
  have acked := TcpLayerTopTimersTickRtoCond.synAcked_false_iff matched four order flight
  have limits := TcpLayerTopTimersRtoRfc.thresholds_of_row matched four order flight limit acked
  have regime := TcpLayerTopTimersTickRecordInputs.zeroWindowRegime_eq_rtoZwp matched four open_ order flight
  obtain ⟨-, clock, count⟩ := recovery.retrans_origin_sync four flight
  have probes := (matched.retrans_sync four flight).2.1
  refine ⟨⟨_, by rw [limits]; exact ite_eq_right fun far => finite.ne (congrArg UScalar.val far), ?_⟩, ?_⟩
  · rw [conn.R1_RETRANSMISSIONS_val] at enough
    simp only [reached, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true]
    refine ⟨by have := count ▸ enough; omega, ?_⟩
    change _ ≤ now.val - UScalar.val (if TcpLayerTopTimersTickRtoCond.rtoZwp row then _ else _) at elapsed
    have since : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = some
        (if TcpLayerTopTimersTickRtoCond.rtoZwp row then row.retrans.probe_since else row.retrans.retry_since).val := by
      unfold rtoStallSince
      rw [show proj (entries inc.log) = inc.proto from rfl, regime]
      cases zero : TcpLayerTopTimersTickRtoCond.rtoZwp row with
      | false => exact clock
      | true =>
        have shut : row.send.window = 0#u64 := by simpa using (Bool.and_eq_true_iff.mp zero).2
        exact (probes shut).trans (ite_eq_right fun far => started ⟨zero, (ite_eq_left zero).trans far⟩)
    have come := TcpLayerTopTimersRtoRfc.rto_stall_time_le times since
    simp only [decide_eq_true_eq] at elapsed
    exact ⟨_, since, ((Nat.le_sub_iff_add_le' come).mp elapsed).trans later⟩
  · refine Bool.eq_false_iff.mpr fun answered => ?_
    obtain ⟨shut, yes⟩ := ((matched.alive_sync four).2.2.1 open_).mpr answered
    refine unanswered ⟨fun syn => ?_, shut, TcpEffect.resendAnswered_iff.mpr
      ⟨yes, fun flat => flight.ne (congrArg UScalar.val flat).symm⟩⟩
    rw [matched.syn_probe_unanswered four syn] at yes
    cases yes

end TcpLayerTopStreamR2
