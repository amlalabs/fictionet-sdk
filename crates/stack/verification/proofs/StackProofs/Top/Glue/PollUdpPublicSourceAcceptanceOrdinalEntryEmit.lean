import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicUdpOrdinalEntry.source_head_cleared {entry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    (tracked : entry.sourceEntry = some e) (head : e.pos = 0) :
    entry.sourceHeadLeft e.slot = { entry with queued := none } := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => cases tracked
    | some queue =>
      cases queue with
      | ordinary => cases tracked
      | source source =>
        have eq : source = e := Option.some.inj tracked
        subst source
        have slot : e.settled.slot = e.slot := e.settled_slot
        have pos : e.settled.pos = 0 := e.settled_pos.trans head
        suffices empty : (if e.settled.slot = e.slot ∧ e.settled.pos = 0 then none
            else some (e.settled.onRow e.slot fun o => o.at_ (o.pos - 1))).map
              PublicUdpOrdinalPosition.source = none by
          simp only [PublicUdpOrdinalEntry.sourceHeadLeft, Option.bind_some]
          congr
        simp [slot, pos]

end StackGlue.Poll
