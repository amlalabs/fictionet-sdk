import TcpLayer.Inv.TopInv.RowDefs.ProbePast
import TcpLayer.Lemmas.Emit.Retrans.WindowProbes
import TcpLayer.Lemmas.Stream.R1
import TcpLayer.Lemmas.Stream.ResendGate
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl

/-! # R1 and R2 when a probe of a closed window goes

A later probe goes only once an expiry of the persist timer owes it, and that expiry gives the user negative advice at R1
(RFC 9293 section 3.8.3 (b)). `plan_row` holds a probe to R2 at the time it goes, as it holds a resend. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerTopStreamProbe

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)} {x : Tx} {clock : U64}

/-- A segment that is a window probe goes behind a closed window with nothing in flight. -/
theorem shut_of_probe (probe : isWindowProbe a tr x.seg = true) : Shut a tr := by
  simp only [isWindowProbe, windowWaits, Bool.and_eq_true] at probe
  exact probe.1.1.1

/-- A probe that follows another one without an answer is owed by an expiry, or was put off by the layer below. -/
theorem owed_of_started (stall : ProbeStall row a tr) (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (on : TcpEffect.probing row = true) (asks : TcpEffect.askDue row = true) (past : ProbePast clock row)
    (le : row.now.val ≤ clock.val) (started : (windowProbes a tr).2.2 ≠ none) :
    row.retrans.probe_owed = .Owed ∨ row.retrans.first_handoff = .Deferred := by
  unfold TcpEffect.askDue at asks
  rw [ite_eq_left on] at asks
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at asks
  rcases asks.1 with owed | ⟨come, finite⟩
  · refine .inl ?_
    change row.incarnation.retrans.probe_owed = _
    cases is : row.incarnation.retrans.probe_owed <;> simp_all
  · cases put : row.retrans.first_handoff
    · exact absurd (stall.unprobed put (past.unprobed_of_due four open_ on ⟨come.trans le, finite⟩)) started
    · exact .inr rfl

/-- A probe that is due and that R2 denies is owed, or the layer below put it off: before the first one R2 counts from
nothing. -/
theorem probeStopped_of_due (stall : ProbeStall row a tr) (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (on : TcpEffect.probing row = true) (asks : TcpEffect.askDue row = true) (past : ProbePast clock row)
    (le : row.now.val ≤ clock.val) (blocked : R2Blocked row clock) : ProbeStopped row clock := by
  refine ⟨owed_of_started stall four open_ on asks past le fun none_ => blocked.2.1 ?_, blocked⟩
  obtain ⟨window, -, acked, -⟩ := TcpEffect.probing_iff.mp on
  have synced : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => acked.ne (congrArg UScalar.val same).symm
  have since : row.incarnation.retrans.probe_since = seq.FAR :=
    UScalar.eq_of_val_eq (by simpa using stall.first.symm.trans none_)
  simp [synced, window, since]

/-- **R1 at a probe**: the user has had negative advice since the last probe, and R1 was reported with the reports on. -/
theorem r1ProbeAtSend (sync : WindowProbeSync row a tr) (four : HasFourTuple row.state)
    (goes : isWindowProbe a tr x.seg = true →
      row.state ≠ .TimeWait ∧ TcpEffect.probing row = true ∧ TcpEffect.askDue row = true)
    (past : ProbePast clock row) (le : row.now.val ≤ clock.val) :
    TcpLayerTopStreamR1.R1ProbeAtSend tcpEndpointConfig a tr x := by
  intro i s n sent before probe reached _ last
  obtain ⟨open_, on, asks⟩ := goes probe
  have stall := sync.stall four open_ (shut_of_probe probe)
  have three : 3 ≤ (windowProbes a tr).2.1 := of_decide_eq_true reached
  have owed := owed_of_started stall four open_ on asks past le fun none_ => by
    rw [windowProbes_eq_none none_] at three
    exact absurd three (by decide)
  obtain ⟨k, t, later, advice⟩ := stall.advised owed three i s n sent before last
  exact ⟨⟨k, t, later, (List.getElem?_eq_some_iff.mp advice).1, advice⟩, sync.told four open_⟩

/-- **R2 at a probe**: the gate that let it go says that R2 is not reached. -/
theorem r2ProbeAtSend (sync : WindowProbeSync row a tr) (four : HasFourTuple row.state)
    (goes : isWindowProbe a tr x.seg = true →
      row.state ≠ .TimeWait ∧ TcpEffect.probing row = true ∧ ¬ R2Blocked row clock)
    (setting : r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
      if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val))
    (time : x.t = clock.val) :
    TcpLayerTopTimersSendEndpoint.R2ProbeAtSend tcpEndpointConfig a tr x := by
  intro probe r2 is
  obtain ⟨open_, on, gate⟩ := goes probe
  obtain ⟨window, flat, acked, -⟩ := TcpEffect.probing_iff.mp on
  have stall := sync.stall four open_ (shut_of_probe probe)
  rw [show (windowThresholds tcpEndpointConfig tr).2 = _ from setting] at is
  split at is
  · cases is
  next finite =>
  obtain rfl := Option.some.inj is
  left
  by_contra reached
  simp only [windowProbesReached, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at reached
  obtain ⟨count, first, started, over⟩ := reached
  have counted := stall.count
  have since := started.symm.trans stall.first
  split at since
  · cases since
  next runs =>
  obtain rfl := Option.some.inj since
  have synced : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => by rw [same] at acked; exact lt_irrefl _ acked
  have limit := lt_of_le_of_ne (le_far row.settings.r2_ms) fun off => finite (UScalar.eq_of_val_eq off)
  have r1 := conn.R1_RETRANSMISSIONS_val
  refine gate ⟨fun answered => (TcpEffect.resendAnswered_iff.mp answered.2.2).2 flat, ?_⟩
  simp only [synced, window, decide_false, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Bool.false_eq_true, true_and]
  refine ⟨runs, limit, ?_, ?_⟩
  · rw [time] at over
    simp only [conn.Conn.retrans] at over
    omega
  · simp only [conn.Conn.retrans] at counted
    omega

end TcpLayerTopStreamProbe
