import StackProofs.Effect.Sockets.UdpQueueLengths
import StackProofs.Top.Accept.UdpSendRefused
import StackProofs.Top.Accept.UdpWaiting
import UdpLayer.Top.QueueRoom

/-! # Why a UDP send queue has no room

The queue finds no place for a datagram only when it has fewer octets, holds as many datagrams as it can, or has no run of octets
as long as this one free (`refused_of_place`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {ends : addresses.Address × SourceCheck} {why : sockets.udp.UdpSendError}

theorem refused_of_place (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends))
    (none_ : udpSplitPlace p.udp row (udpWhole entry len) = ok none)
    (room : udpNoRoom p.udp row.tx (udpWhole entry len) = ok why) (addressing : iface.Addressing) (clock : Nat) :
    DatagramRefused s r g addressing clock handle ((g.optionsNow handle).length + len.val) to_ why := by
  rw [← udpWhole_now stands.reached stands.program minted selected found]
  obtain ⟨q, _, state, _⟩ := stands.reached.udp.aligned
  obtain ⟨_, _, octets, queue⟩ := (state.body.fifo slot row
    (udp_row_inside p.storage.udpLayer.rows state.body.count read) read).tx
  have mine := (stands.program.udps handle).mpr ⟨_, udpNamed_of_selected minted selected⟩
  obtain ⟨entries, size⟩ := (stands.sizes.udpSockets handle mine slot row selected.row read).lengths (by simp)
    queue.view.hmeta queue.view.hpay
  have many := waiting_length stands.reached stands.records stands.unowed read queue.view
  have sum := waiting_sum id stands.reached stands.records stands.unowed read queue.view
  rw [queue.view.len] at many
  obtain rfl := Library.ok_inj ((udpNoRoom_of_view queue.view _).symm.trans room)
  split
  · exact .never (by scalar_tac)
  refine .full slot row.port (udp_row_port stands minted selected read (udpSplitEnds_source (udpSendEnds_taken found)).1)
    (by scalar_tac) ?_
  rcases UdpLayerTop.place_none queue.view queue.packed none_ with all | long | ⟨some_, more⟩
  · exact .inl (by omega)
  · scalar_tac
  · refine .inr ⟨fun empty => some_ (List.eq_nil_of_length_eq_zero (by rw [many, empty]; rfl)), ?_⟩
    simp only [id] at sum
    omega

#print axioms refused_of_place

end StackAccept
