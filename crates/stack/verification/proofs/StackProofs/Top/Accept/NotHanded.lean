import StackProofs.Top.Accept.CallTimes
import StackProofs.Top.Accept.DialSyns
import StackProofs.Top.Accept.HeardInside
import StackProofs.Top.Accept.OpensAway
import StackProofs.Acceptance.NotAlone

/-! # A call hands TCP nothing for a dial inside the host, while nothing of its other end went there -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before at_ after : p.State} {call : PublicCall p before after} {s : Settings}
  {m mid next : PublicModel p} {part seen : List (PublicObservation p)} {g : Program} {r : Records} {step : Step} {d : Dial}
  {K : TcpProtoSpec.Bytes → Prop}

/-- So it is in every part of the call: `log` is IP's record after the part. -/
theorem DialSyns.not_handed {medium : fictionet_layer_link.Medium} (syns : DialSyns medium g r) (opens : OpensAway r)
    (holds : StackAcceptJoin.HoldsSettings s next) (reached : PublicReached p before m)
    (there : PublicReached p after next) (saw : call.Saw m next seen) (follows : m.Follows seen next) (shown : StepOf call step)
    (dialled : d ∈ g.dials) (dated : d.now ≤ step.now) (within : part ⊆ seen) (reached' : PublicReached p at_ mid)
    (through : m.Follows part mid) {log : Records} (is : log.ipLog = mid.ipLog) (outside : Outside s log d K) :
    ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps part) d.toFlow.pair K := by
  obtain ⟨_, _, _, _, opened⟩ := syns.opened dialled
  obtain ⟨_, -, -, port⟩ := opens _ _ (TcpTop.mem_subLog_of_entry opened) _ _ _ _ _ _ rfl rfl
  have base := through.base.trans follows.base.symm
  exact outside.not_handed is (holds.ip.trans (congrArg (·.ipCfg) base.symm)) reached' through port fun _ _ _ among =>
    (msOf_mono dated).trans (ip_event_time reached saw follows there shown _ (List.filterMap_subset _ within among) _ rfl).ge

end StackAccept
