import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollNativeRoutedLiftIcmpV6Replay
import StackProofs.Top.Glue.PollNativeRoutedLiftIcmpV6Model
import StackProofs.Top.Glue.PollAnyIpV6ArrivalTransport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Icmp

/-! Exact native whole ICMPv6 body on the reached routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Reached native whole ICMPv6 result with exact IPv6 output and the original
IPv4 route list. -/
structure RoutedIcmpV6Post
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Type where
  arrived : RoutedV6IcmpArrival
  host : StackHost R MB
  out : Upward
  action : Icmp6Action
  owe : List StackBoundary.Frame
  sg6 : Option U128
  fragments : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)
  run : v6.icmp (ipMem R MB) s.host now false p = ok (arrived, host)
  selected : ∀ gw, sg6 = some gw →
    ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst s.host.now.val (some gw.bv)
  step : Whole.Step (hostConfigWithStatic wide none sg6) ipChoices q
    (.icmp6 now.val (wire p.val) (castOf link != .unicast) out action owe)
    { q with owed := q.owed ++ owe, sent6Frag := fragments }
  readout : (match (generalizing := false) arrived with
    | .Done => out = .none
    | .Up u => ReadUp6 u (.upward out)
    | .Held | .Refused _ => False)
  inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host }
    { q with owed := q.owed ++ owe, sent6Frag := fragments }
  clock : host.now = s.host.now

/-- The actual whole ICMPv6 operation preserves the routed state across all
supported native MTUs. The result carries the unchanged IPv4 Redirect. -/
theorem native_v6_icmp_routed_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (takes : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (room : (∃ hlt : offset.val < p.length, p.val[offset.val] = 128#u8) → s.host.icmp.len.val < s.host.icmp.count.val)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val)) :
    Nonempty { post : RoutedIcmpV6Post (times := times) c e4 e6 r4 r6 g4 g6 s q now link p
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) //
      redirOf post.host = redirOf s.host } := by
  let sV6 : StackDriven.IpState R MB := { s with host := clearV4Host s.host }
  let qV6 : Whole.State := { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
  have orig : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 sV6 qV6 := inv.toEvolvedV6Only
  obtain ⟨wf, limit, endLe, source, destination, jumbo, walk0⟩ := native_v6_decode_ok_readback p header decode
  rw [tail] at walk0
  have walk : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper 58 offset.val) := walk0
  have h40 : 40 ≤ p.length := by simpa [wire_length] using wf.1
  have bounds := chainUpperAt_bounds _ _ _ _ _
    (chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
      (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
      58 offset.val (by unfold ipv6Walk at walk; rw [ite_eq_right jumbo] at walk; exact walk))
  have fits : offset.val ≤ header.end.val := by
    have dataLen : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
      unfold v6Payload slice
      simp only [List.length_take, List.length_drop]
      have enough : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := wf.2.2
      omega
    have := bounds.2
    rw [dataLen] at this
    change header.end.val = 40 + v6PacketPayloadLength (wire p.val) at limit
    omega
  have accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val) 58 offset.val :=
    accepted6_taking.2 ⟨wf, addressed, (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo).upper _ _ walk⟩
  by_cases normalMtu : 576 ≤ c.mtu.val
  · obtain ⟨post⟩ := v6_icmp_taking sV6 qV6 now takes.router link p header offset (orig.toEvolved (Or.inl normalMtu))
      aged room decode tail addressed accepted h40 wf.2.1 bounds.1 fits endLe bound limit source destination
    obtain ⟨fragments', shape, step⟩ := whole_icmp6_restore_ipv4_routes post.step
    let host' : StackHost R MB := restoreV4Host s.host post.h'
    let next : Whole.State := { q with owed := q.owed ++ post.owe, sent6Frag := fragments' }
    have core := post.core
    have redir : redirOf host' = redirOf s.host := by
      unfold redirOf host' restoreV4Host
      dsimp only
      rw [core.redirect4_src, core.redirect4_dst, core.redirect4_tos, core.redirect4_gw]
      rfl
    have checked := post.inv
    rw [shape] at checked
    have kept : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next := {
      memLaws := checked.memLaws, within := checked.within, stored := checked.stored, cfgOk := inv.cfgOk
      pmax := checked.pmax.frame rfl rfl rfl, addr4 := checked.addr4, addr6 := checked.addr6
      groups4Len := checked.groups4Len, groups4Take := checked.groups4Take
      groups6Len := checked.groups6Len, groups6Take := checked.groups6Take
      last4 := inv.last4, last4Redir := inv.last4Redir
      redirGateway := fun hset => by
        change s.host.redirect4_set = true at hset
        change bcastHop4 e4 post.h'.redirect4_gw = false
        rw [core.redirect4_gw]; exact inv.redirGateway hset
      routeCache := {
        last4_empty := inv.routeCache.last4_empty
        last6_valid := checked.routeCache.last6_valid }
      slots := checked.slots, owed := checked.owed
      icmpCountHalf := checked.icmpCountHalf, icmpSizeMtu := checked.icmpSizeMtu, icmpSizeMax := checked.icmpSizeMax
      owedWire := checked.owedWire, limit := checked.limit, limit4 := checked.limit4
      limitLeNow := checked.limitLeNow, nowBelowMax := checked.nowBelowMax
      paths := by rw [redir]; exact inv.paths
      ident4Valid := checked.ident4Valid, ident4Clock := checked.ident4Clock
      ident4Deadline := checked.ident4Deadline, sent4Ids := checked.sent4Ids
      heldNone := checked.heldNone
      routes4Len := checked.routes4Len, routes4Take := checked.routes4Take
      routes6Len := checked.routes6Len, routes6Take := checked.routes6Take
      expiry6Min := checked.expiry6Min, expiry4Min := checked.expiry4Min, agedLe := checked.agedLe
      slotsFrozen := checked.slotsFrozen, ringFrozen := checked.ringFrozen
      dataRoom := checked.dataRoom, reassemblyData4 := checked.reassemblyData4
      sound := checked.sound, v4Live := checked.v4Live
      pmtu := checked.pmtu, pmtu4 := checked.pmtu4, acquiring4 := checked.acquiring4
      sixLen := checked.sixLen, six := checked.six, sixValid := checked.sixValid, holdNone := checked.holdNone }
    refine ⟨⟨{
      arrived := post.a, host := host', out := post.out, action := post.act, owe := post.owe
      sg6 := post.sg6, fragments := fragments'
      run := v6_icmp_clearV4 s.host post.h' now p header offset post.a decode tail post.icmp_ok
      selected := post.route_ok, step := step, readout := post.arrival_out, inv := kept, clock := core.now }, redir⟩⟩
  · obtain ⟨empty, _⟩ := orig.e6_nil_and_v6_len_zero_of_lt_1280 (by omega)
    obtain rfl : taken6 = none := by
      cases taken6 with
      | none => rfl
      | some _ => exact absurd empty (takes.router rfl)
    rw [hostConfigTaking_none] at addressed accepted ⊢
    obtain ⟨post⟩ := v6_icmp_native_of_lt_1280 sV6 qV6 now link p header offset orig
      (by omega) decode tail addressed accepted h40 wf.2.1 bounds.1 fits endLe bound limit source destination
    obtain ⟨fragments', shape, step⟩ := whole_icmp6_restore_ipv4_routes post.step
    have fragmentsSame : fragments' = q.sent6Frag := (congrArg Whole.State.sent6Frag shape).symm
    subst fragments'
    have noChange : { q with owed := q.owed ++ [], sent6Frag := q.sent6Frag } = q := by cases q; simp
    refine ⟨⟨{
      arrived := post.a, host := s.host, out := post.out, action := post.act, owe := []
      sg6 := none, fragments := q.sent6Frag
      run := v6_icmp_clearV4 s.host sV6.host now p header offset post.a decode tail post.icmp_ok
      selected := fun _ impossible => by cases impossible
      step := step, readout := post.arrival_out, inv := noChange.symm ▸ inv, clock := rfl }, rfl⟩⟩

/-- The same with nothing taken in. -/
theorem native_v6_icmp_routed_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (room : (∃ hlt : offset.val < p.length, p.val[offset.val] = 128#u8) → s.host.icmp.len.val < s.host.icmp.count.val)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    Nonempty { post : RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 s q now link p //
      redirOf post.host = redirOf s.host } := by
  have law := native_v6_icmp_routed_taking (TakenAddress.fits6_none e6)
    inv now aged link p header offset room decode tail bound
    (by rw [hostConfigTaking_none]; exact addressed)
  rwa [hostConfigTaking_none] at law

/-- The actual whole ICMPv6 operation preserves the routed state across all
supported native MTUs. The native caller's ring and clock gates come first. -/
theorem native_v6_icmp_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (room : (∃ hlt : offset.val < p.length, p.val[offset.val] = 128#u8) → s.host.icmp.len.val < s.host.icmp.count.val)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    Nonempty (RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 s q now link p) := by
  obtain ⟨post, _⟩ := native_v6_icmp_routed_redirect inv now aged link p header offset room
    decode tail bound addressed
  exact ⟨post⟩

end StackGlue.Poll
