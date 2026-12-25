import IpLayer.Top.HeaderReady
import StackProofs.Top.Accept.PacketOf
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollNetTraceWriteProducer

/-! # The frame of a transport's unit

`CarriesUnit` says what the frame of a unit holds, as the octet readers of `StackProofs.Acceptance.Wire` read it, and
`FrameOf.carries` that the frame Link made of its packet does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines.Calls (pad)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The frame carries `octets` for `request`: the link header names the family, the packet is one for the request, and
what follows it is Link's padding of zeros. -/
structure CarriesUnit (medium : fictionet_layer_link.Medium) (request : IpSend U32 Unit) (octets frame : List U8) :
    Prop where
  typed : typeIs medium frame (if isV6 request.destination then 0x86DD else 0x0800)
  packet : ∃ packet n, packetIn medium frame = packet ++ List.replicate n 0#u8 ∧ PacketOf request octets packet

/-- The next hop is of the family of the destination. -/
private theorem hop_family {ip : StackDriven.IpState p.R p.MB} {request : IpSend U32 Unit}
    {head : layer.Header (fictionet_interface_packets.Frame U32)}
    (ready : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.R p.MB) ip.host request = ok (.Now head)) :
    isV6 head.requested.next_hop = isV6 request.destination := by
  cases to_ : request.destination with
  | V4 =>
    obtain ⟨_, hop⟩ := IpLayerPads.header_for_ipv4_hop _ ip request head to_ ready
    rw [hop]; rfl
  | V6 =>
    obtain ⟨_, hop⟩ := ip_ready_v6_next_hop to_ (IpLayerTop.header_ready.mpr ⟨ready, rfl⟩)
    rw [hop]; rfl

theorem octet_append {l : List U8} (more : List U8) {i : Nat} (inside : i < l.length) :
    octet (l ++ more) i = octet l i := by
  simp [octet, List.getElem?_append_left inside]

/-- The two octets that follow the first `i` of a frame, as a number. -/
theorem word_at {front : List U8} (two : List U8) (rest : List U8) {i : Nat} (at_ : front.length = i)
    (pair : two.length = 2) :
    word (front ++ (two ++ rest)) i = word two 0 := by
  match two, pair with
  | [a, b], _ => simp [word, octet, ← at_]

/-- A number written big-endian reads back. -/
theorem word_be (n : U16) : word (core.num.U16.to_be_bytes n).val 0 = n.val := by
  simp [word, octet, core.num.U16.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]
  have := n.hBounds
  rw [Nat.shiftRight_eq_div_pow]
  scalar_tac

/-- The frame that Link made of the packet for `request` carries it. -/
theorem _root_.StackGlue.Poll.FrameOf.carries {s s' : Stack p.R p.MB} {request : IpSend U32 Unit}
    {head : layer.Header (fictionet_interface_packets.Frame U32)} {octets packet frame : List U8}
    (framed : FrameOf s s' head.requested packet (isIpMediumBool s.link.medium) frame)
    (ready : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.R p.MB) s.ip.host request = ok (.Now head))
    (holds : PacketOf request octets packet) : CarriesUnit s.link.medium request octets frame := by
  have family := hop_family ready
  cases medium : s.link.medium <;> rw [medium] at framed <;> cases framed
  case Ip => exact ⟨trivial, packet, 0, by simp [packetIn, linkHeader], holds⟩
  case Ethernet =>
    rename_i mac _ _
    refine ⟨?_, packet, _, by
      rw [packetIn, linkHeader, pad, List.append_assoc]; exact List.drop_left' (by simp), holds⟩
    rw [← family]
    simp only [pad, List.append_assoc, typeIs]
    rw [← List.append_assoc mac.val, word_at _ _ (by simp) (by simp)]
    rw [word_be]
    cases head.requested.next_hop <;> simp [ethernetKind, isV6, fictionet_layer_link.IPV4, fictionet_layer_link.IPV6]

end StackAccept
