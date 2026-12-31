import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue

/-! # What a bind puts on UDP's record

A bind works on the table that the copy of the interface's settings leaves, and the copy puts nothing on the record.
`Saw.bind_items`: nothing where the table refused the bind by itself, else the layer's bind and its answer.
`udpBind_calls`: for a bind that is taken one call, with the port the layer answered for the handle's row.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {items : List UdpItem} {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {at_ : sockets.ListenEndpoint}
  {answer : core.result.Result Unit sockets.udp.BindError} {now : p.Sockets}
  {ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle at_ = ok (answer, now)}

/-- What passed at UDP's upper side in a bind on the table `table`. -/
def UdpBindItems (table : p.UdpTable) (handle : sockets.UdpHandle) (at_ : sockets.ListenEndpoint)
    (items : List UdpItem) : Prop :=
  (items = [] ∧ ∀ slot row, ¬ UdpBindEnters p.udp table handle slot row) ∨
  ∃ slot row outcome final, UdpBindEnters p.udp table handle slot row ∧
    fictionet_layer_udp.Udp.bind_at (udpMemOf p.udp) table.udp slot
      { address := at_.address, port := at_.port, remote := none } = ok (outcome, final) ∧
    items = udpCallItems (.Bind { address := at_.address, port := at_.port, remote := none }, Slice.new U8)
      (some (.Bound outcome (UdpLayerSim.boundHandle slot outcome)), Slice.new U8)

/-- A bind made the step of one. -/
theorem udpBind_made {after : p.State} {call : PublicCall p before after}
    (bind : shownBy call = .udpBind handle at_ answer) (saw : call.Saw m next seen) : call.UdpMadeOf m next seen := by
  cases saw with
  | made _ _ _ _ named => exact named
  | nothing _ free => cases call <;> cases bind; cases free
  | receiveLimit => cases bind
  | poll _ polls => cases call <;> cases bind; cases polls
  | taken => cases bind
  | tcp _ _ named | setting _ _ _ _ named | udp _ _ _ named => cases call <;> cases bind; exact (named : False).elim

theorem _root_.StackGlue.Poll.PublicCall.Saw.bind_items
    (saw : (PublicCall.bindUdp handle minted at_ answer now ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) :
    ∃ iface copied table, UdpBindTable before iface copied ∧
      sockets.udp_calls.UdpSockets.bind p.udp copied handle at_ = ok (answer, table) ∧
      now = { before.sockets with udp := table } ∧ UdpBindItems copied handle at_ items := by
  obtain ⟨iface, copied, table, here, bind, is_⟩ := public_bind_of_run ran
  refine ⟨iface, copied, table, here, bind, is_, ?_⟩
  obtain ⟨_, _, _, _, _, again, settings, step, rfl⟩ := udpBind_made rfl saw
  obtain rfl := here.unique again
  rw [PublicObservation.udps_append] at read
  rcases step with ⟨-, rfl, none_⟩ | ⟨slot, row, outcome, final, enters, run, _, _, _, _, -, rfl⟩
  · exact .inl ⟨read.unique (settings.2.2.2.2.2.2.items.append .nil), none_⟩
  · exact .inr ⟨slot, row, outcome, final, enters, run,
      read.unique (settings.2.2.2.2.2.2.items.append (.of_ran _ _))⟩

theorem udpBind_calls {ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle at_ =
      ok (.Ok (), now)} (saw : (PublicCall.bindUdp handle minted at_ (.Ok ()) now ran).Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) :
    ∃ iface copied, UdpBindTable before iface copied ∧ ∃ (slot : Usize) (row : fictionet_layer_udp.Socket p.U p.P)
      (port : ReceivePort), UdpBindEnters p.udp copied handle slot row ∧ slot.val = handle.row.val ∧
      (∃ next, fictionet_layer_udp.Udp.bind_at (udpMemOf p.udp) copied.udp slot
        { address := at_.address, port := at_.port, remote := none } = ok (.Bound port, next)) ∧
      udpCalls (ordinaryIn items) = [.bound ⟨at_.address, at_.port, none⟩ port slot] := by
  obtain ⟨iface, copied, table, here, bind, -, passed⟩ := saw.bind_items read
  obtain ⟨slot, row, port, enters, there, -, bound⟩ := (udpSockets_checked_bind_of_run bind).bound_at
  have free : UdpLayerSim.Unbound (udpMemOf p.udp) row := by
    cases (UdpLayerSim.bind_at_effect _ _ _ _ _ _).mp bound with
    | named _ read free | drawn _ read free => exact Option.some.inj (Library.ok_inj (read.symm.trans there)) ▸ free
  obtain ⟨_, _, entries, _⟩ := p.storage.udpEntries copied.entries
  obtain ⟨_, selected⟩ := udpSplitEntryAt_of_row_of entries enters
  refine ⟨iface, copied, here, slot, row, port, ⟨enters, there, free⟩, selected.row, ⟨_, bound⟩, ?_⟩
  rcases passed with ⟨-, none_⟩ | ⟨_, _, _, _, ⟨enters', -⟩, bound', rfl⟩
  · exact (none_ slot row ⟨enters, there, free⟩).elim
  · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (enters.symm.trans enters'))
    cases (Prod.mk.inj (Library.ok_inj (bound.symm.trans bound'))).1
    rfl

#print axioms PublicCall.Saw.bind_items
#print axioms udpBind_calls

end StackAccept
