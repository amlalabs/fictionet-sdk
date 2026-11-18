import Http3EngineSpec.EncoderPermission
import Http3EngineSpec.EncoderOrderRun

namespace Http3Engine.Refinement

/-- Local encoder commands carry both their exact queue effect and the
QPACK state transition. Application insertions additionally preserve the
particular occurrence's never-index protection. -/
def LocalEncoderRefines (state : Connection) (event : Event) (next : Connection) : Prop :=
  match event with
  | .encode instruction source =>
      next.peerSettings = state.peerSettings ∧
      next.lower = state.lower ++ [.encoder (state.localEncoder.getD 0) instruction] ∧
      Qpack.EncoderStep Qpack.floorLimits (encoderView state.peerSettings state.qpack)
        (.instruction instruction (instruction.encode false false))
        (encoderView next.peerSettings next.qpack) ∧
      ∀ field, source = some field →
        Qpack.EncoderStep Qpack.floorLimits (encoderView state.peerSettings state.qpack)
          (.insertField field instruction (instruction.encode false false))
          (encoderView next.peerSettings next.qpack)
  | _ => True

theorem core_local_encoder_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state next : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events state) (step : CoreStep c state event next) :
    LocalEncoderRefines state event next := by
  cases step <;> try trivial
  case encode instruction source table admitted =>
    have static : c.staticTable = normativeStaticTable := configuration.2.1
    have accepted := admitted.2.1
    rw [static] at accepted
    refine ⟨rfl, rfl, encoder_admission_transition (run_encoder_table_order execution)
      accepted admitted.2.2.1 Qpack.floorLimits, ?_⟩
    intro field same
    subst source
    exact encoder_source_transition static (run_encoder_table_order execution) admitted Qpack.floorLimits

#print axioms core_local_encoder_refines

end Http3Engine.Refinement
