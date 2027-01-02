import StackProofs.Effect.Iface.Stayed
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import UdpLayer.Top.SentUnit

/-! # When a packet to the host itself finds no place inside the host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The poll has taken in as many packets of the host itself as it may. Or the packet that a transport offers, a header
of its family and `len` octets, is too long for IP or for the octets behind the reassemblies. -/
def NoPlaceInside (s : ifaceOn! lm im) : Prop :=
  iface.egress.LOCAL_TURN_LIMIT ≤ s.local_turns ∨ ∃ rq header, ∃ len total : Usize,
    fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip rq = ok (.Now header) ∧
    rq.payload.val = min len.val 4294967295 ∧ header.len + len = ok total ∧
    (tx.can_wrap_local_len rq total = ok false ∨
      fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) s.stack.ip.reasm total = ok none)

/-- It finds none, though the poll may take in more packets of the host itself. -/
abbrev HeldInside (s : ifaceOn! lm im) : Prop := ¬ iface.egress.LOCAL_TURN_LIMIT ≤ s.local_turns ∧ NoPlaceInside s

private theorem sum_least {a b total : Usize} (sum : a + b = ok total) : a ≤ total := by
  have added := UScalar.add_equiv a b
  rw [sum] at added
  exact Nat.le_of_add_right_le added.2.1.ge

/-- The length a transport asks for is that of its unit, up to the largest number of the field. -/
theorem length_min {len : Usize} {payload : U32} (run : fictionet_interface_datagrams.length len = ok payload) :
    payload.val = min len.val 4294967295 := by
  obtain ⟨_, count, value⟩ := DatagramsEffect.length_val len
  cases Library.ok_inj (count.symm.trans run)
  exact value

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

/-- A segment that is left for the next poll had no place. -/
theorem _root_.StackEffect.Iface.TcpStayed.no_place
    (stayed : StackEffect.Iface.TcpStayed tcp udp s set .Full s' set') : NoPlaceInside s' := by
  obtain ⟨offered, headed, -, size, back⟩ := stayed
  cases back with
  | full spent =>
    exact spent.imp_right fun refused => ⟨_, _, _, _, headed, length_min (tcp_unit_request offered).1, size,
      StackEffect.Tx.emit_local_tcp_none (sum_least size) refused⟩

/-- A datagram that is left for the next poll had no place. -/
theorem _root_.StackEffect.Iface.UdpStayed.no_place
    (stayed : StackEffect.Iface.UdpStayed tcp udp s set .Full s' set') : NoPlaceInside s' := by
  obtain ⟨offered, headed, -, size, back⟩ := stayed
  cases back with
  | full spent =>
    exact spent.imp_right fun refused => ⟨_, _, _, _, headed, UdpLayerTop.udp_prepare_payload offered, size,
      StackEffect.Tx.emit_local_udp_none (sum_least size) refused⟩

end StackGlue.Poll
