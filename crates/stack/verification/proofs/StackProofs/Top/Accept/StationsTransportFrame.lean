import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import IpLayer.Top.HeaderDestination4
import StackProofs.Top.Accept.StationsAway
import StackProofs.Top.Accept.StationsRest
import StackProofs.Top.Accept.StationsTransport
import StackProofs.Top.Accept.UnitFrame
import StackProofs.Top.Accept.WrotePacket
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # The station of the frame of a TCP segment or a UDP datagram

A step of a transport asks IP for the hop of its packet and Link for the address of that hop, on one stack. When the
stack has the addresses and the routes of the program (`HasSettings`), the frame goes to the right station
(`TransportFrame.station`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll IpLayerHost

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- IP and Link have the addresses `held` and the routes `routes`. -/
structure HasSettings {im : IpMemory} (stack : stackOn! lm im) (held : List (Nat × Nat)) (routes : List given.GivenRoute) :
    Prop where
  held : held = netsOf (liveAddrs4 stack.ip)
  sizes : ∀ e ∈ liveAddrs4 stack.ip, e.«prefix».val ≤ 32
  valid : ∀ e ∈ liveAddrs4 stack.ip, e.address.val / 2 ^ 24 < 224
  broadcasts : BroadcastsOf stack.link (liveAddrs4 stack.ip)
  few : routes.length ≤ 8
  routes : ∃ own, liveRoutes4 stack.ip = rowsOf (routes.foldl (IpGiven.routeStep own routes) given.Routing.NONE) ∧
    stack.ip.host.config.gateway4 = (routes.foldl (IpGiven.routeStep own routes) given.Routing.NONE).gateway4

/-- Four octets of the packet in a frame, as a number. -/
private theorem long_in {frame packet pad : List U8} (is : frame.drop 14 = packet ++ pad) {i : Nat}
    {a : Std.Array U8 4#usize} (field : (packet.drop i).take 4 = a.val) :
    long frame (14 + i) = (core.num.U32.from_be_bytes a).val := by
  have size : i + 4 ≤ packet.length := by
    have := congrArg List.length field
    simp at this; omega
  have at_ {k : Nat} (small : k < 4) : octet frame (14 + i + k) = octet a.val k := by
    rw [← field, Nat.add_assoc, ← octet_drop, is, octet_append pad (by omega)]
    simp [octet, small]
  have value : (core.num.U32.from_be_bytes a).val = long a.val 0 := by
    rw [CodecMeaning.u32_from_be_bytes]
    match a.val, a.property with
    | [x0, x1, x2, x3], _ =>
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, long, word, octet]
      simp
      omega
  rw [value]
  unfold long word
  rw [← at_ (k := 0) (by omega), ← at_ (k := 0 + 1) (by omega), ← at_ (k := 0 + 2) (by omega),
    ← at_ (k := 0 + 2 + 1) (by omega)]
  rfl

variable {p : PublicProfile} {turn : p.TransportTurn} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
  {head : layer.Header (fictionet_interface_packets.Frame U32)} {room packet : Slice U8} {frame : List U8}

/-- The packet of a transport is not of ICMP or IGMP. -/
theorem TransportFrame.notOfIp (made : TransportFrame turn request head room packet frame)
    (ethernet : turn.iface.stack.link.medium = .Ethernet) (number : request.protocol = 6#u8 ∨ request.protocol = 17#u8) :
    NotOfIp frame := by
  intro ipv4
  obtain ⟨typed, inside, pad, is, holds⟩ := made.framed.carries made.header made.holds
  rw [ethernet] at typed is
  have v4 : isV6 request.destination = false := by
    cases is : isV6 request.destination with
    | false => rfl
    | true => rw [is] at typed; cases ipv4.symm.trans typed
  unfold PacketOf at holds
  simp only [v4, Bool.false_eq_true, ↓reduceIte] at holds
  obtain ⟨-, version, -, protocol, -⟩ := holds
  have long : 9 < inside.length := by
    by_contra short
    rw [octet, List.getElem?_eq_none (by omega)] at protocol
    rcases number with is | is <;> rw [is] at protocol <;> cases protocol
  have there : octet frame 23 = request.protocol.val := by
    rw [show 23 = 14 + 9 from rfl, ← octet_drop, show frame.drop 14 = _ from is, octet_append _ (by omega), protocol]
  rw [there]
  rcases number with is | is <;> rw [is] <;> decide

/-- **The frame of a transport's packet goes to the right station.** No Redirect is in force (`plain`), and with a
route installed IP is at the poll clock (`timed`). No router is a group (`single`), which `set_routes`
refuses. -/
theorem TransportFrame.station (made : TransportFrame turn request head room packet frame) {dev : p.D}
    {m : PublicModel p} (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ m)
    (ethernet : turn.iface.stack.link.medium = .Ethernet) (plain : redirOf turn.iface.stack.ip.host = none)
    (timed : HasRoutes turn.iface.stack.ip →
      turn.iface.stack.ip.host.now.val = Machines.callTime turn.iface.stack.last_now)
    {g : Program} {step : Step} (settings : HasSettings turn.iface.stack (heldBy step.addressing false) g.routes)
    (now : turn.iface.stack.last_now.val = step.now.toNat / 1000) (soon : step.now.toNat / 1000 < U64.max)
    {told : List (Nat × List U8)} (called : LinkLayerTop.LinkTold told turn.iface.stack.link)
    (heard : ∀ row ∈ LinkLearn.rows turn.iface.stack.link, LinkLearn.Live row turn.iface.stack.link.now →
      (row.address.val, row.link.val) ∈ toldBy g step)
    (ipv4 : word frame 12 = 0x0800) (own : long frame 26 ∈ (heldBy step.addressing false).map Prod.fst)
    (single : ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14)
    (sent : List (List U8)) : RightStation g step sent frame := by
  obtain ⟨typed, inside, pad, is, holds⟩ := made.framed.carries made.header made.holds
  rw [ethernet] at typed is
  obtain ⟨da, to_⟩ : ∃ da, request.destination = .V4 da := by
    cases to_ : request.destination with
    | V4 da => exact ⟨da, rfl⟩
    | V6 => rw [to_] at typed; cases ipv4.symm.trans typed
  obtain ⟨live, -⟩ := reached.ipRel
  obtain ⟨c, e4, e6, r4, r6, _, at_⟩ := live
  have inv := at_.inv
  obtain ⟨_, _, sent, -⟩ := inv.header4_source to_ made.header
  obtain ⟨-, -, -, -, -, selected, chosen⟩ := ipNativeRouted_header4_now inv sent to_ made.header
  obtain rfl : liveAddrs4 turn.iface.stack.ip = e4 := inv.live.1
  obtain rfl : triedRoutes4 turn.iface.stack.ip = r4 := inv.routes4_tried
  obtain rfl : turn.iface.stack.ip.host.config = c := inv.cfgEq
  obtain ⟨routed, rows, gateway⟩ := settings.routes
  rw [plain] at chosen
  obtain ⟨sa, _, hop, from_, -, -, -, goes⟩ := id chosen
  unfold PacketOf at holds
  simp only [to_, from_, isV6, Bool.false_eq_true, ↓reduceIte, octetsOf] at holds
  have source : long frame 26 = _ := long_in (i := 12) is holds.2.2.2.2.2.1
  have destination : long frame 30 = _ := long_in (i := 16) is holds.2.2.2.2.2.2
  have right := nativeWrap4_right settings.few settings.sizes soon gateway (fun some_ => by
    rw [timed (.of_routes4 (mt triedRoutes4_eq_nil.mp (rows ▸ some_))), callTime_eq_val_of_lt_max (now ▸ soon), now])
    (fun _ => rows ▸ IpLayerTop.mem_triedOrder) chosen from_ to_ goes (by
      rw [settings.held, source] at own
      obtain ⟨_, listed, same⟩ := List.mem_map.mp own
      obtain ⟨e, there, rfl⟩ := List.mem_map.mp listed
      exact List.any_eq_true.mpr ⟨e, there, beq_iff_eq.mpr (UScalar.eq_of_val_eq same)⟩)
  dsimp only at right
  rw [← source, ← destination] at right
  have station : LinkLayerTop.Station told turn.iface.stack.link hop (frame.take 6) := by
    have framed := made.framed
    rw [ethernet] at framed
    cases framed with
    | ethernet resolved =>
      have station := LinkLayerTop.send_to_station called ethernet goes resolved
      rw [AddressOctets.u32_from_to] at station
      rwa [Machines.Calls.pad, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' (by simp)]
  have whole : 20 ≤ inside.length := by
    have := congrArg List.length holds.2.2.2.2.2.2
    simp at this; omega
  have first : word frame 20 % 2 ^ 13 = 0 := by
    rw [← holds.2.2.2.2.1, show 20 = 14 + 6 from rfl, word, ← octet_drop, Nat.add_assoc, ← octet_drop, show frame.drop 14 = _ from
        is,
      octet_append _ (by omega), octet_append _ (by omega), word]
  refine rightStation_of_hop (made := step.now) first settings.held settings.valid
      (goesTo_of_station settings.broadcasts heard station)
    (destination ▸ fun zero => (IpLayerTop.header_for_destination4 made.header to_).1 (by simp [zero]))
    (by rw [settings.held, destination]; exact not_held_of_away reached ethernet (to_ ▸ made.away)) ?_ (.inl rfl) single
  split_ifs at right ⊢ with near
  · rw [right, destination]
  · exact right

#print axioms TransportFrame.station

end StackAccept
