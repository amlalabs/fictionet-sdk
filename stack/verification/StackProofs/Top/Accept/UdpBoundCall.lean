import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue

/-! # What a bind that is taken puts on UDP's record

`udpBind_calls`: one call, the bind of the endpoint asked for, with the port the layer answered for the handle's row.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {items : List UdpItem} {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {at_ : sockets.ListenEndpoint}
  {table : p.UdpTable} {ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle at_ = ok (.Ok (), table)}

/-- What a bind saw is what UDP's table did for it. -/
private theorem bind_saw {after : p.State} {call : PublicCall p before after} {answer}
    (bind : shownBy call = .udpBind handle at_ answer) (saw : call.Saw m next seen) :
    (∃ record, call.UdpCallsOf m record) ∨ call.UdpMadeOf m next seen := by
  cases saw with
  | nothing _ free => cases call <;> cases bind <;> cases free
  | receiveLimit => cases bind
  | poll _ polls => cases call <;> cases bind <;> cases polls
  | tcp _ _ named | setting _ _ _ _ named => cases call <;> cases bind <;> exact (named : False).elim
  | udp _ _ record named => exact .inl ⟨record, named⟩
  | made _ _ _ _ named => exact .inr named

theorem udpBind_calls (saw : (PublicCall.bindUdp handle minted at_ (.Ok ()) table ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) :
    ∃ (slot : Usize) (port : ReceivePort), slot.val = handle.row.val ∧
      (∃ next, fictionet_layer_udp.Udp.bind_at (udpMemOf p.udp) before.sockets.udp.udp slot
        { address := at_.address, port := at_.port, remote := none } = ok (.Bound port, next)) ∧
      udpCalls (ordinaryIn items) = [.bound ⟨at_.address, at_.port, none⟩ port slot] := by
  obtain ⟨slot, row, port, lookup, here, free, bound⟩ := (udpSockets_checked_bind_of_run ran).bound_at
  obtain ⟨_, _, entries, _⟩ := p.storage.udpEntries before.sockets.udp.entries
  obtain ⟨_, selected⟩ := udpSplitEntryAt_of_row_of entries lookup
  refine ⟨slot, port, selected.row, ⟨_, bound⟩, ?_⟩
  rcases bind_saw rfl saw with ⟨_, no⟩ | ⟨_, _, _, _, ⟨lookup', -⟩, bound', _, _, _, _, rfl⟩
  · exact (no.2 slot row ⟨lookup, here, free⟩).elim
  · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (lookup.symm.trans lookup'))
    obtain rfl := (Prod.mk.inj (Library.ok_inj (bound.symm.trans bound'))).1
    rw [read.ordinary_eq, (udpRan_seen_udp _ _).2]
    rfl

#print axioms udpBind_calls

end StackAccept
