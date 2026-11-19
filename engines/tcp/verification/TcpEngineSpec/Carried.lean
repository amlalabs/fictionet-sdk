import TcpEngineSpec.Opened

/-!
The spec invariants the machine carries in `Mid` beside its well-formedness
(the Fable audit of 2026-11-18, decision 4): `Tcb.Opened` and
`Tcb.Unacked` (fork S, `Opened.lean`) and the local MSS inside the MSS
option's 16-bit field (RFC 9293 section 3.7.1; `ValidConfig` gives it at
the start and no event changes it). Each is kept by every step, so a core
reads them through `Ready` with no premise of its own.
-/

namespace TcpSpec

/-- The invariants `Mid` carries for the cores: the peer's FIN only in a
state past it, the octets counted for the delayed ACK at most RCV.NXT,
and the local MSS a 16-bit value. -/
def Tcb.Carried (t : Tcb) : Prop :=
  t.Opened ∧ t.Unacked ∧ t.localMss ≤ 65535

/-- Every step keeps them. -/
theorem step_carried (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (wf : t.Wf)
    (h : t.Carried) : (step t c time ev).1.Carried :=
  ⟨step_opened t c time ev h.1, step_unacked t c time ev wf h.2.1,
    by rw [step_localMss]; exact h.2.2⟩

/-- Moving the clock keeps them. -/
theorem advance_carried (t : Tcb) (time : Tick) (h : t.Carried) : (advance t time).Carried := h

/-- The start has them. -/
theorem initial_carried (cfg : Tcb) (recovery : Bool) (valid : ValidConfig (initial cfg recovery)) :
    (initial cfg recovery).Carried := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, mss, -⟩ := valid
  exact ⟨fun h => by simp [initial] at h, ⟨by simp [initial], fun _ => rfl⟩, mss⟩

#print axioms step_carried
#print axioms initial_carried

end TcpSpec
