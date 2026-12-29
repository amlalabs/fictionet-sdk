import StackProofs.Top.Accept.SizesHeld
import StackProofs.Top.Accept.UdpSendRefused
import StackProofs.Top.Accept.UdpWaiting
import UdpLayer.Top.QueueRoom

/-! # Why a UDP send queue has no room

The queue finds no place for a datagram only when it holds as many as it can, or no run of octets as long as this one is
free (`full_of_place`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize}

theorem full_of_place (stands : StandsWith o s n before m g r) (sizes : SizesHeld s before) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row)) (bound : row.port ≠ 0#u16)
    (none_ : udpSplitPlace p.udp row len = ok none) (addressing : iface.Addressing) (clock : Nat) :
    DatagramRefused s r g addressing clock handle len.val to_ .WouldBlock := by
  obtain ⟨q, _, state, _⟩ := stands.reached.udp.aligned
  obtain ⟨_, _, octets, queue⟩ := (state.body.fifo slot row
    (udp_row_inside p.storage.udpLayer.rows state.body.count read) read).tx
  obtain ⟨metas, there, places⟩ := sizes.udpPlaces slot row read
  cases Library.ok_inj (there.symm.trans queue.view.hmeta)
  have cap : s.udp.payload_bytes.val ≤ octets.length := by
    rw [← sizes.udpCap, stands.holds.udpStart]
    exact (by cases q.live <;> rfl : (UdpLayerTop.cfgWithLive m.base.udpCfg q.live).cap = _) ▸ queue.cap
  have many := waiting_length stands.reached stands.records stands.unowed read queue.view
  have sum := waiting_sum id stands.reached stands.records stands.unowed read queue.view
  rw [queue.view.len] at many
  refine .full slot row.port (udp_row_port stands minted selected read bound) ?_
  rcases UdpLayerTop.place_none queue.view queue.packed none_ with all | long | ⟨some_, more⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · refine .inr (.inr ⟨fun empty => some_ (List.eq_nil_of_length_eq_zero (by rw [many, empty]; rfl)), ?_⟩)
    simp only [id] at sum
    omega

#print axioms full_of_place

end StackAccept
