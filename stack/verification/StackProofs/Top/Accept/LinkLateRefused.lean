import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkAllDone
import StackProofs.Top.Accept.LinkWakeLate
import StackProofs.Top.Accept.PollSettlement

/-! # No timer of Neighbor Discovery is late after a poll that sends

Either no timer of Link is due, or the device refused a frame of Link's own, and its record ends with the device's
"later" (`LinkRestsOnRecord`), which the text reads only when the device refused (`refused_of_call`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept.CallRan

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem link_not_late (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) :
    ¬ LinkNow s (r.and (recordsSeen seen items)) fun q => NdLate s step.noRoom q (msOf step.now) := by
  rintro ⟨q, runs, late⟩
  rw [c.ran.shown.said] at sending
  have none_ := no_anycast_of_reached c.there (c.stood.link.step c.stood.with_.reached c.low c.ordered.valid.follows).noAnycast
  have rests := (c.saw.poll_kept (by cases call <;> first | rfl | cases sending)).2.2
    (by cases call <;> first | rfl | cases sending) none_
  have time := last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead
  rw [← c.ran.shown.clock_after] at time
  rw [time] at rests
  obtain rests | ⟨refused, -, ahead⟩ := rests
  · exact link_late_not_ahead c.there c.starts c.holds.link c.records.linkLog runs late (fun _ => rfl)
      (time ▸ (link_ahead c.there none_ rests le_rfl (le_max_left _ _)).by_)
  · exact link_late_not_ahead c.there c.starts c.holds.link c.records.linkLog runs late
      (fun _ => (ite_eq_left (c.ran.refused_of_call refused)).symm) ahead

end StackAccept.CallRan
