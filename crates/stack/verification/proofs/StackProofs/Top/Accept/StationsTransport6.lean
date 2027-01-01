import LinkLayer.Top.RouterListed
import LinkLayer.Top.Station6
import StackProofs.Top.Accept.NumberOf6
import StackProofs.Top.Accept.StationsHop6
import StackProofs.Top.Accept.UnitFrame
import StackProofs.Top.Accept.WrotePacket

/-! # The station of the IPv6 frame of a TCP segment or a UDP datagram

IP's hop is right (`PublicReached.hop6_right`), and Link's address for it came in a message of Neighbor Discovery, or is the one
of the group (`LinkConfigRel.send_to_station6`): `TransportFrame.station6`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop LinkLayerForm LinkLayerNdCore LinkLayerState StackGlue.Poll
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAccept

/-- What came for the hop on Link's record came for it in the words of the text. -/
private theorem names_of_named6 {crossed : LinkCrossed} {came : List (List U8)} {hop : U128} {mac : Std.Array U8 6#usize}
    (all : ∀ frame, .below frame ∈ crossed → frame.bytes.val ∈ came)
    (named : Named6 crossed (ip6Of hop) (macOf mac)) : Names came hop.val mac.val := by
  obtain ⟨ip, m, address, ⟨frame, there, receiver, ether, icmp, carried, valid⟩, is, gives⟩ := named
  refine ⟨_, all frame there, ip, m, address, _, ⟨receiver, ether, icmp, carried, valid⟩, is, macOf_toList _, ?_⟩
  cases body : m.body <;> rw [body] at gives <;> exact ⟨gives.1 ▸ numberOf_ip6Of hop, gives.2⟩

/-- An address is one of a group when its first octet is 255. -/
private theorem group_head (a : Std.Array U8 16#usize) :
    a.val.head? = some 255#u8 ↔ (core.num.U128.from_be_bytes a).val / 2 ^ 120 = 255 := by
  rw [CodecMeaning.u128_from_be_bytes]
  match a.val, a.property with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15], _ =>
    simp only [List.head?_cons, Option.some.injEq, UScalar.eq_equiv, Wire.beNat, List.foldl_cons, List.foldl_nil]
    scalar_tac

/-- The next hop is no group when the destination, the routers of the program and the advertised ones are none. -/
private theorem NextHop6.single {held : List (Nat × Nat)} {routes : List given.GivenRoute} {failed : addresses.Address → Prop}
    {listed : Nat → Prop} {clock : Int} {da : Std.Array U8 16#usize} {hop : Nat}
    (right : NextHop6 held routes failed (fun hop => listed hop ∧ hop / 2 ^ 120 ≠ 255) clock (.V6 da) hop)
    (routers : ∀ r ∈ routes, ¬ NotForRouters r.via_router) (alone : valueOf (.V6 da) / 2 ^ 120 ≠ 255) :
    NextHop6 held routes failed listed clock (.V6 da) hop ∧ hop / 2 ^ 120 ≠ 255 := by
  unfold NextHop6 at right ⊢
  split_ifs at right ⊢
  · exact ⟨right, right ▸ alone⟩
  · refine ⟨right.imp_right fun ⟨none_, listed, _⟩ => ⟨none_, listed⟩, ?_⟩
    obtain ⟨before, r, after, split, leads, rfl, -⟩ | ⟨-, -, single⟩ := right
    · exact fun group => routers r (split ▸ by simp) (by rw [NotForRouters, leads.2.1]; exact .inr group)
    · exact single

variable {p : PublicProfile} {turn : p.TransportTurn} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
  {head : layer.Header (fictionet_interface_packets.Frame U32)} {room packet : Slice U8} {frame : List U8}

/-- **The IPv6 frame of a transport's packet goes to the right station.** `silent` and `listed`: what Link's record says is what the
text asks of a router that did not answer, and of one that advertised itself. -/
theorem TransportFrame.station6 (made : TransportFrame turn request head room packet frame) {dev : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ m) (clear : turn.iface.changed = false)
    (ethernet : turn.iface.stack.link.medium = .Ethernet)
    (link : configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu .Ethernet True (unlimitedStack turn.iface.stack).link
      m.linkLog m.linkEvents)
    (bound : m.base.linkCfg.configuredMtuBound = true)
    {s : Settings} {g : Program} {r more : Records} {step : Step} {before : List (List U8)} {now : U64}
    (latest : (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).latest m.ipLog ≤ now.val)
    (soon : now.val < U64.max) (is : now.val = step.now.toNat / 1000)
    (timed : HasRoutes turn.iface.stack.ip → turn.iface.stack.ip.host.now.val = now.val)
    (addressing : heldBy step.addressing true = heldBy turn.iface.cx.asked true)
    (routes : g.routes = turn.iface.cx.given_routes.list) (routers : ∀ r ∈ g.routes, ¬ NotForRouters r.via_router)
    (all : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ g.got.map Prod.snd ++ step.read)
    (number : request.protocol = 6#u8 ∨ request.protocol = 17#u8)
    (silent : ∀ via : Std.Array U8 16#usize, .unreachable (via.val.map _root_.Link.ofWire) true ∈
      m.linkLog.flatMap (linkConfigRfc m.base.linkCfg).up → Failed s (r.and more) (g.sent.map Prod.snd ++ before) (.V6 via))
    (listed : 1280 ≤ m.base.mtu.val → ∀ hop : U128, routerNamed m.base.linkCfg m.linkLog = some (natBytes 16 hop.val) →
      Listed s r more step.now hop.val)
    (ipv6 : word frame 12 = 0x86dd) {dst : addresses.Address} (v6 : isV6 dst = true)
    (to_ : octetsOf dst = (frame.drop 38).take 16) : RightStation6 s g r more step before frame dst := by
  obtain ⟨typed, inside, pad, is_, holds⟩ := made.framed.carries made.header made.holds
  rw [ethernet] at typed is_
  replace is_ : frame.drop 14 = inside ++ _ := is_
  obtain ⟨da, goal⟩ : ∃ da, request.destination = .V6 da := by
    cases goal : request.destination with
    | V6 da => exact ⟨da, rfl⟩
    | V4 => rw [goal] at typed; cases ipv6.symm.trans typed
  unfold PacketOf at holds
  simp only [goal, isV6, ↓reduceIte] at holds
  obtain ⟨-, -, protocol, source, destination⟩ := holds
  have long : 40 ≤ inside.length := by
    have := congrArg List.length destination
    simp [octetsOf] at this; omega
  obtain rfl : dst = .V6 da := by
    rw [show 38 = 14 + 24 from rfl, ← List.drop_drop, is_, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), destination] at to_
    cases dst with
    | V4 => cases v6
    | V6 a => exact congrArg _ ((Std.Array.eq_iff _ _).mpr to_)
  obtain ⟨sa, from_⟩ : ∃ sa, request.source = .V6 sa := by
    cases from_ : request.source with
    | V6 sa => exact ⟨sa, rfl⟩
    | V4 => have := congrArg List.length source; simp [from_, octetsOf] at this; omega
  have whole : octet frame 20 ≠ 44 := by
    rw [show 20 = 14 + 6 from rfl, ← octet_drop, is_, octet_append _ (by omega), protocol]
    rcases number with is | is <;> rw [is] <;> decide
  obtain ⟨to6, goes⟩ := ip_ready_v6_next_hop goal (IpLayerTop.header_ready.mpr ⟨made.header, rfl⟩)
  obtain ⟨mac, first, six, rel, station⟩ : ∃ mac : Std.Array U8 6#usize, frame.take 6 = mac.val ∧
      1280 ≤ m.base.mtu.val ∧ LinkConfigRel m.base.linkCfg (unlimitedStack turn.iface.stack).link m.linkLog m.linkEvents ∧
      Station6 m.linkEvents to6 mac := by
    have framed := made.framed
    rw [ethernet] at framed
    cases framed with
    | ethernet resolved =>
      have resolved := (LinkLayerTop.send_to_any_limit _ core.num.Usize.MAX _).trans
        ((congrArg (Std.bind · _) resolved).trans (Std.bind_ok ..))
      simp only [configuredLinkLogRelForMedium] at link
      split at link
      next six =>
        exact ⟨_, by rw [Machines.Calls.pad, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' (by simp)],
          six, link.1, link.1.send_to_station6 bound ((LinkLayerTop.limited_medium ..).trans ethernet) goes resolved⟩
      next => exact absurd resolved (link.1.never_sends6 goes)
  unfold RightStation6
  rw [ite_eq_right fun later => whole later.1]
  split
  next group =>
    cases goes.symm.trans (reached.hop6_group from_ goal made.header group)
    rw [Station6, ite_eq_left ((group_head da).mpr group)] at station
    simp [first, station, octetsOf]
  next alone =>
    obtain ⟨hop, there, right⟩ := reached.hop6_right (failed := Failed s (r.and more) (g.sent.map Prod.snd ++ before))
      (listed := fun hop => Listed s r more step.now hop ∧ hop / 2 ^ 120 ≠ 255) clear latest soon is timed from_ goal
      made.header alone silent fun hop last => ⟨listed six hop last, rel.last_router_single bound (by
        rw [last, LinkLayerState.ip6Of_toList, bytes16, IcmpChecksum.natBytes_wire]; rfl)⟩
    obtain ⟨right, single⟩ := (routes ▸ addressing ▸ right).single routers alone
    cases goes.symm.trans there
    rw [Station6, ite_eq_right (mt (group_head _).mp (by rwa [AddressOctets.u128_from_to])), AddressOctets.u128_from_to] at station
    exact ⟨hop.val, first ▸ names_of_named6 all station, right⟩

#print axioms TransportFrame.station6

end StackAccept
