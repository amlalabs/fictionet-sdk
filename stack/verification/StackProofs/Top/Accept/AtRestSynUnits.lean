import StackProofs.Top.Accept.PacketOf
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceWriteProducer
import UdpLayer.Top.SentUnit

/-! # The frame of a transport's unit, and which units are TCP's

IP has the units of TCP and of UDP interleaved, and their protocol numbers tell them apart (`tcp_units`). `CarriesUnit`
says what the frame of a unit holds, as the octet readers of `StackProofs.Acceptance.Wire` read it, and
`FrameOf.carries` that the frame Link made of its packet does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The frame carries `octets` for `request`: the link header names the family, the packet is one for the request, and
what follows it is Link's padding. -/
structure CarriesUnit (medium : fictionet_layer_link.Medium) (request : IpSend U32 Unit) (octets frame : List U8) :
    Prop where
  typed : typeIs medium frame (if isV6 request.destination then 0x86DD else 0x0800)
  packet : ∃ packet pad, packetIn medium frame = packet ++ pad ∧ PacketOf request octets packet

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
    obtain ⟨_, hop⟩ := ip_ready_v6_next_hop to_ ((IpEffect.header_effect _ ip ip _ _).mpr ⟨ready, rfl⟩)
    rw [hop]; rfl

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
  case Ip => exact ⟨trivial, packet, [], by simp [packetIn, linkHeader], holds⟩
  case Ethernet =>
    rename_i mac _ _
    refine ⟨?_, packet, _, by
      rw [packetIn, linkHeader, pad, List.append_assoc]; exact List.drop_left' (by simp), holds⟩
    rw [← family]
    simp only [pad, List.append_assoc, typeIs]
    rw [← List.append_assoc mac.val, word_at _ _ (by simp) (by simp)]
    rw [word_be]
    cases head.requested.next_hop <;> simp [ethernetKind, isV6, fictionet_layer_link.IPV4, fictionet_layer_link.IPV6]

/-! ## The units of TCP -/

section Units

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

theorem mem_writtenUnits {h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {request : Rd} {octets : List U8} :
    (request, octets) ∈ writtenUnitsDown h ↔ .unit request octets ∈ downs h := by
  simp only [writtenUnitsDown, List.mem_filterMap]
  exact ⟨fun ⟨item, mem, is⟩ => by cases item <;> cases is; exact mem, fun mem => ⟨_, mem, rfl⟩⟩

/-- Two lists that a test tells apart come back out of their interleaving. -/
theorem _root_.Machines.Calls.Interleave.filter_first {α : Type} {merged first second : List α} {test : α → Bool}
    (run : Interleave merged first second) (yes : ∀ x ∈ first, test x = true) (no : ∀ x ∈ second, test x = false) :
    merged.filter test = first := by
  induction run <;> simp_all

end Units

/-- What UDP gave IP has UDP's protocol number. -/
private theorem udp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {items : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing m.udp.log items) {request : IpSend U32 Unit} {octets : List U8}
    (gave : .down (.unit request octets) ∈ items) : request.protocol = 17#u8 := by
  have ordinary : .down (.unit request octets) ∈ m.udp.log.model → request.protocol = 17#u8 := fun here => by
    obtain ⟨_, _, split⟩ := List.mem_iff_append.mp
      (List.mem_filterMap.mpr ⟨_, here, rfl⟩ : Item.unit request octets ∈ downs m.udp.log.model)
    obtain ⟨⟨q, e, req, sent⟩, asked⟩ := UdpLayerTop.sent_units_as_asked crossed.udp rfl split
    exact (asked q e req sent).protocol
  generalize m.udp.log = log at crossing ordinary
  induction crossing with
  | nil => cases gave
  | model item _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · exact ordinary (List.mem_append_right _ (List.mem_singleton.mpr (List.mem_singleton.mp new)))
  | wrote _ asks _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · cases List.mem_singleton.mp new
      exact asks.protocol.trans (by simp [fictionet_layer_udp.PROTOCOL])
  | _ => simp_all [PublicUdpLog.model]

/-- TCP's units are those of IP's that have TCP's protocol number. -/
theorem tcp_units {m : PublicModel p} (crossed : PublicCrossed p m) :
    writtenUnitsDown m.tcpEvents = m.transportUnits.filter (·.1.protocol = 6#u8) := by
  obtain ⟨items, _, crossing, _, linked, merged⟩ := crossed.upper
  refine ((linked.written_transport_units merged).filter_first (fun (request, octets) gave => ?_)
    (fun (request, octets) gave => ?_)).symm
  · obtain ⟨o, _, read⟩ := LinkMtu.forall₂_mem_left crossed.tcp.down (mem_writtenUnits.mp gave)
    rcases o with ⟨_, _, _ | _⟩ | _ <;> first | exact read.elim | exact decide_eq_true read.2.2.1
  · obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp (mem_writtenUnits.mp gave)
    cases e <;> cases is
    simp [udp_protocol crossed crossing inside]

end StackAccept
