import TcpEngineSpec.Carried
import TcpEngineSpec.SendFacts

/-!
Every step keeps `Tcb.Carried`, and the start has it. Apart from
Carried.lean because TS2's send facts are proved over the guarded core,
which imports the shell, which carries `Tcb.Carried`.
-/

namespace TcpSpec

/-- Every step keeps them. -/
theorem step_carried (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (wf : t.Wf)
    (h : t.Carried) (cycle : ev.IssInCycle) : (step t c time ev).1.Carried :=
  ⟨step_opened t c time ev h.1, step_unacked t c time ev wf h.2.1,
    by rw [step_localMss]; exact h.2.2.1,
    step_segments t c time ev h.2.2.2.1,
    step_issBelow t c time ev h.2.2.2.2.1 cycle,
    step_sack t c time ev wf h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2,
    step_deferredMore t c time ev h.more.1,
    step_scaleWord t c time ev h.scaleWord, step_synText t c time ev h.synText,
    step_pendingSyn t c time ev h.pendingSyn, step_pathMtu t c time ev h.more,
    step_probeMtu t c time ev h.more, SendFacts.step t c time ev cycle h.sendFacts⟩

/-- The start has them. -/
theorem initial_carried (cfg : Tcb) (recovery : Bool) (valid : ValidConfig (initial cfg recovery)) :
    (initial cfg recovery).Carried := by
  have bound : (initial cfg recovery).pathMtu < 2 ^ 32 := by
    unfold ValidConfig at valid
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, mss, -⟩ := valid
  exact ⟨fun h => by simp [initial] at h, ⟨by simp [initial], fun _ => rfl⟩, mss,
    initial_segments cfg recovery, initial_issBelow cfg recovery, initial_sack cfg recovery,
    initial_deferredMore cfg recovery, initial_scaleWord cfg recovery,
    initial_synText cfg recovery, initial_pendingSyn cfg recovery, bound,
    initial_probeMtu cfg recovery, SendFacts.initial cfg recovery⟩

#print axioms step_carried
#print axioms initial_carried

end TcpSpec
