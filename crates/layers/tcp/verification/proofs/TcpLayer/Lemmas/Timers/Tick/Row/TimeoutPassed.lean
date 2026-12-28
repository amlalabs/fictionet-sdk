import TcpLayer.Lemmas.Row.Reads.Shut
import TcpLayer.Lemmas.Timers.Tick.Row.FirstProbe
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # A row that waited the whole user timeout may end

RFC 9293 section 3.9.1.1: whether a segment waits, sent or put off, or the first unanswered probe of a closed
window, the log's user timeout has run out as well. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

/-- A listener's half-open row waits until its SYN,ACK was due again (`resent`). -/
theorem userTimeout_passed {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {deviceMtu : U32} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64} (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (waits : WaitsAgree row inc)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (set_ : row.user_timeout_ms ≠ seq.FAR) (positive : 1 ≤ row.user_timeout_ms.val)
    (unanswered : ¬ (row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true ∧ row.send.una ≠ row.send.iss))
    (synUnanswered : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (relistens_ : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (resent : ¬ (TcpEffect.halfOpenPassive row = true ∧ row.retrans.retransmissions = 0#u8))
    (waiting : TcpEffect.undelivered row = true)
    (passed : (TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val ≤ now.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = true := by
  have timeout := matched.settings_sync.2.2.2.1
  rw [ite_eq_right set_] at timeout
  have began : TcpEffect.undeliveredSince row ≠ seq.FAR := fun far => by
    rw [far] at passed
    have := u64_val_le_far now
    omega
  by_cases probing : TcpEffect.probing row = true
  · have window := (waits.window open_).trans probing
    have first := first_probe matched four open_ probing window
    rw [ite_eq_right began] at first
    exact TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_true_of_probes window
      (windowProbesAnswered_of_some (by rw [first]; rfl)) timeout first passed
  · have segment := (undelivered_iff_waits.mp waiting).resolve_right fun probed =>
      probing ((matched.window_probe_sync.asks four open_).probing (.inl probed))
    obtain ⟨position, since, -⟩ := waits.waiting segment
    have silent : probesAnswered inc.agreed inc.proto = false := by
      by_contra answered
      obtain ⟨closed, yes⟩ := ((matched.alive_sync four).2.2.1 open_).mpr (Bool.not_eq_false _ ▸ answered)
      have acked : row.send.una ≠ row.send.iss := fun syn => answered (synUnanswered syn)
      refine unanswered ⟨closed, TcpEffect.resendAnswered_iff.mpr ⟨yes, fun flat => ?_⟩, acked⟩
      have shut := TcpLayerTopRowRecovery.shut_of_zeroWindow matched four open_ issUna flat.symm acked closed
      refine probing ((matched.window_probe_sync.stall four open_ shut).waits ?_)
      have past := issUna.lt_of_ne fun same => acked (UScalar.eq_of_val_eq same.symm)
      rwa [TcpEffect.undeliveredSince, ite_eq_left ⟨closed, past⟩] at began
    refine TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_true_of _ _ _ _ _ _ silent timeout position ?_
      (since.resolve_right fun never => began never.1) passed
    refine (Bool.eq_false_or_eq_true (relistens inc.agreed inc.proto)).symm.imp id fun again => ?_
    exact Nat.pos_of_ne_zero fun none_ => resent ⟨relistens_ again, (waits.counted segment).mpr none_⟩

/-- Such a row may close for the timeout. -/
theorem userTimeout_closes {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {deviceMtu : U32} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now : U64} (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (waits : WaitsAgree row inc)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (set_ : row.user_timeout_ms ≠ seq.FAR) (positive : 1 ≤ row.user_timeout_ms.val)
    (unanswered : ¬ (row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true ∧ row.send.una ≠ row.send.iss))
    (synUnanswered : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (relistens_ : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (resent : ¬ (TcpEffect.halfOpenPassive row = true ∧ row.retrans.retransmissions = 0#u8))
    (waiting : TcpEffect.undelivered row = true)
    (passed : (TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val ≤ now.val) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TcpLayerTopTimersCloseRfc.TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .idleUserTimeout := by
  refine ⟨?_, userTimeout_passed matched four open_ waits issUna set_ positive unanswered synUnanswered relistens_ resent waiting
    passed⟩
  change timeWait inc.agreed inc.proto = false
  rw [(matched.state_sync four).1]
  cases state : row.state <;> simp_all

end TcpLayerTopTimersTickRow
