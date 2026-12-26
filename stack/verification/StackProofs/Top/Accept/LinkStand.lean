import StackProofs.Top.Accept.LookupsOver
import StackProofs.Top.Accept.NoAnycast
import StackProofs.Top.Accept.PutOffKept
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollReturnsNeighbour

/-! # What stands of Link between two calls

`LinkStand state m`: the native Link is what its own calls made of a new one, and none of them put a frame off
(`LinkCalled`); no event of the model's log asks for an anycast address; what IP put off still waits for Link
(`PutOffWaits`); and no lookup is put off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

structure LinkStand (state : p.State) (m : PublicModel p) : Prop where
  called : LinkLayerTop.LinkCalled .DEFAULT False state.ifaceState.stack.link
  noAnycast : ∀ e ∈ m.linkLog, SetsNoAnycast e
  putOff : PutOffWaits m.base.medium state.ifaceState.stack.link state.ifaceState.stack.ip
  over : state.ifaceState.stack.lookups ≠ .PutOff

theorem LinkStand.of_start (start : PublicNetStart p before) (made : p.InitialModel start m) : LinkStand before m :=
  ⟨start.linkCalled, sets_no_anycast_of_start made, StackAccept.put_off_start start _, StackAccept.lookups_over_start start⟩

theorem LinkStand.step (stand : LinkStand before m) (reached : PublicReached p before m) {call : PublicCall p before after}
    {seen : List (PublicObservation p)} (shown : call.LowerShown seen) (follows : m.Follows seen next) :
    LinkStand after next where
  called := call.keeps_linkCalled stand.called
  noAnycast e there := by
    rw [follows.linkLog] at there
    exact (List.mem_append.mp there).elim (stand.noAnycast e) (sets_no_anycast_of_shown shown e)
  putOff := follows.base ▸ StackAccept.PublicCall.keeps_put_off call reached stand.over stand.putOff
  over := call.keeps_lookups_over reached stand.over

end StackAcceptJoin
