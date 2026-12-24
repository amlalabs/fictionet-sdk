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
  {table : p.UdpTable}
  {ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle at_ = ok (.Ok (), table)}

/-- The step of a bind is a record on the UDP table, or that of a bind the layer heard. -/
private theorem bind_saw {after : p.State} {call : PublicCall p before after}
    (binds : shownBy call = .udpBind handle at_ (.Ok ())) (saw : call.Saw m next seen) :
    (∃ record, call.UdpCallsOf m record) ∨ call.UdpMadeOf m next seen := by
  cases saw with
  | udp _ _ record named => exact .inl ⟨record, named⟩
  | made _ _ _ _ named => exact .inr named
  | receiveLimit => cases binds
  | nothing _ free => cases call <;> first | (cases binds; done) | cases free
  | poll _ polls => cases call <;> first | (cases binds; done) | cases polls
  | tcp _ _ named | setting _ _ _ _ named => cases call <;> first | (cases binds; done) | exact (named : False).elim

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
  rcases bind_saw rfl saw with ⟨_, no⟩ | made
  · exact (no.2 slot row ⟨lookup, here, free⟩).elim
  · obtain ⟨_, _, _, _, ⟨lookup', -⟩, bound', _, _, _, _, rfl⟩ := made
    cases Library.ok_inj (lookup.symm.trans lookup')
    cases Library.ok_inj (bound.symm.trans bound')
    rw [read.ordinary_eq, (udpRan_seen_udp _ _).2]
    rfl

#print axioms udpBind_calls

end StackAccept
