import LayerRfc.TookArrivals
import TcpLayer.Top.Calls.HeardOnRecord
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ProjectCrossed

/-! # What a connection hears in a call, TCP took from IP in it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- A datagram or an ICMP error for a transport. -/
def isUp {D E : Type} : fictionet_interface_datagrams.Up D E → Bool
  | .Upward _ => true
  | _ => false

/-- The segments and the errors that a call puts on the record of a name are no more than TCP took from IP in it. -/
theorem heard_in_call {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {l es : List TcpSettleEv} {h more : List LayerEvSettle}
    (before : l.flatMap (tcpForm config key cookieKey deviceMtu).below = tookBelow tcpReadingWithSettle [] h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es) (h ++ more)) (nm : Nat) :
    (subLog nm (toHostLog (project es))).countP (Heard ·.ev) ≤ (belows more).countP isUp := by
  have took := after.below
  rw [List.flatMap_append, before, tookBelow_append] at took
  have took := base_below.symm.trans (List.append_cancel_left took)
  obtain ⟨_, reads, -⟩ := after.allowed.1.1.1
  rw [project_append, toHostLog_append] at reads
  refine (heard_le_took fun x inside => named_of_heard reads (List.mem_append_right _ (mem_of_mem_subLog inside))).trans ?_
  rw [took]
  exact took_le_belows (P := FromPeer) (R := isUp) (fun _ up h => by cases up <;> first | rfl | exact h.elim)
    (fun _ f h => by cases f <;> exact h)
    (fun t => by refine ⟨fun b is h => ?_, fun b is h => ?_, fun b is h => ?_⟩ <;> cases is <;> exact h) _ _

end TcpTop
