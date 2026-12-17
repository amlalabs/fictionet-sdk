import StackProofs.Top.Glue.PollNetTraceStationCall

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `setHardwareAddr` moves a reached state to a reached state. -/
theorem PublicCall.setHardwareAddr_steps {p : PublicProfile} {before after : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {hardware wanted kept : NetHardwareAddress} {answer : NetHardwareAnswer}
      (ran : NetStationCall p before hardware wanted answer after kept) :
    (PublicCall.setHardwareAddr (p := p) (before := before) hardware wanted kept answer after ran :
      PublicCall p before after).Steps model := by
  cases ran.law reached with
  | taken _ _ _ _ valid reached => exact ⟨_, _, valid _ rfl rfl, reached⟩
  | ip _ reached | refused _ reached => exact .quiet rfl reached

#print axioms PublicCall.setHardwareAddr_steps

end StackGlue.Poll
