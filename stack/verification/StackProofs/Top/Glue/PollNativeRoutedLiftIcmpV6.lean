import StackProofs.Top.Glue.PollNativeEchoLowMtu6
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

/-- The native host asks for a place exactly for an ICMPv6 message of type 128 with no error in it. -/
theorem native_v6_asks_echo {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper protocol offset) :
    ∃ asks, v6.asks_echo header offset p = ok asks ∧
      (asks = true ↔ byteAt (wire p.val) offset.val = 128 ∧
        ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
          (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) e) := by
  obtain ⟨wf, limit, inside, source, destination, _⟩ := native_v6_decode_ok_readback p header decode
  exact v6_asks_echo_spec header offset p (by simpa [wire_length] using wf.1) (native_v6_upper_inside decode tail).2
    inside source destination limit

/-- Reached native whole ICMPv6 result with exact IPv6 output and the original
IPv4 route list. -/
structure RoutedIcmpV6Post
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Type where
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
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host }
    { q with owed := q.owed ++ owe, sent6Frag := fragments }
  clock : host.now = s.host.now
  short : limit6 (wire p.val) < 2 ^ 32
  reply : ∀ out position, action = .reply out → Accepted6 wide (wire p.val) 58 position →
    EchoReply6 c e4 e6 r6 g4 g6 none s.host.now.val
      (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩))
      (wire p.val) position sg6 owe
  silent : ∀ position, action = .discard → Accepted6 wide (wire p.val) 58 position → EchoAt6 (wire p.val) position →
    NoEchoReply6 c e4 e6 g4 g6 (wire p.val)

/-- The actual whole ICMPv6 operation preserves the routed state across all
supported native MTUs. The result carries the unchanged IPv4 Redirect. -/
theorem native_v6_icmp_routed_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (takes : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (room : v6.asks_echo header offset p = ok true → s.host.icmp.len.val < s.host.icmp.count.val)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val)) :
    Nonempty { post : RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 s q now link p
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) //
      redirOf post.host = redirOf s.host } := by
  let sV6 : StackDriven.IpState R MB := { s with host := clearV4Host s.host }
  let qV6 : Whole.State := { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
  have orig : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 sV6 qV6 := inv.toEvolvedV6Only
  obtain ⟨wf, limit, endLe, source, destination, jumbo, walk0⟩ := native_v6_decode_ok_readback p header decode
  rw [tail] at walk0
  have walk : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper 58 offset.val) := walk0
  have h40 : 40 ≤ p.length := by simpa [wire_length] using wf.1
  have short : limit6 (wire p.val) < 2 ^ 32 := by
    rw [← limit]; exact Nat.lt_of_le_of_lt bound (by simp [U32.max, U32.numBits])
  obtain ⟨after, fits⟩ := native_v6_upper_inside decode tail
  have accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val) 58 offset.val :=
    accepted6_taking.2 ⟨wf, addressed, (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo wf.1 wf.2.1
      (native_v6_decode_ok_option_limit p header decode)).upper _ _ walk⟩
  by_cases normalMtu : 576 ≤ c.mtu.val
  · obtain ⟨post⟩ := v6_icmp_taking sV6 qV6 now link p header offset (orig.toEvolved (Or.inl normalMtu))
      aged room decode tail addressed accepted h40 wf.2.1 after fits endLe bound limit source destination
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
    have kept : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } next := { checked with
      cfgOk := inv.cfgOk
      pmax := checked.pmax.frame rfl rfl rfl
      last4 := inv.last4
      last4Redir := inv.last4Redir
      redirGateway := fun hset => by
        change s.host.redirect4_set = true at hset
        change bcastHop4 e4 post.h'.redirect4_gw = false
        rw [core.redirect4_gw]; exact inv.redirGateway hset
      routeCache := {
      last4_empty := inv.routeCache.last4_empty
      last6_valid := checked.routeCache.last6_valid }
      paths := by rw [redir]; exact inv.paths }
    refine ⟨⟨{
      arrived := post.a, host := host', out := post.out, action := post.act, owe := post.owe
      sg6 := post.sg6, fragments := fragments'
      run := v6_icmp_clearV4 s.host post.h' now p header offset post.a decode tail post.icmp_ok
      selected := post.route_ok, step := step, readout := post.arrival_out, inv := kept, clock := core.now, short := short
      reply := post.reply, silent := post.silent }, redir⟩⟩
  · obtain ⟨empty, _⟩ := orig.e6_nil_and_v6_len_zero_of_lt_1280 (by omega)
    obtain rfl : taken6 = none := by
      cases taken6 with
      | none => rfl
      | some _ => exact absurd empty (takes.router rfl)
    rw [hostConfigTaking_none] at addressed accepted ⊢
    obtain ⟨post⟩ := v6_icmp_native_of_lt_1280 sV6 qV6 now link p header offset orig
      (by omega) decode tail addressed accepted h40 wf.2.1 after fits endLe bound limit source destination
    obtain ⟨fragments', shape, step⟩ := whole_icmp6_restore_ipv4_routes post.step
    have fragmentsSame : fragments' = q.sent6Frag := (congrArg Whole.State.sent6Frag shape).symm
    subst fragments'
    have noChange : { q with owed := q.owed ++ [], sent6Frag := q.sent6Frag } = q := by cases q; simp
    refine ⟨⟨{
      arrived := post.a, host := s.host, out := post.out, action := post.act, owe := []
      sg6 := none, fragments := q.sent6Frag
      run := v6_icmp_clearV4 s.host sV6.host now p header offset post.a decode tail post.icmp_ok
      selected := fun _ impossible => by cases impossible
      step := step, readout := post.arrival_out, inv := noChange.symm ▸ inv, clock := rfl, short := short
      reply := fun out _ made => absurd made (post.noReply out)
      silent := fun _ _ _ _ => noEchoReply6_of_lt_1280 inv.cfgOk (by omega) wf.1 addressed }, rfl⟩⟩

/-- The same with nothing taken in. -/
theorem native_v6_icmp_routed_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (room : v6.asks_echo header offset p = ok true → s.host.icmp.len.val < s.host.icmp.count.val)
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
    (room : v6.asks_echo header offset p = ok true → s.host.icmp.len.val < s.host.icmp.count.val)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    Nonempty (RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 s q now link p) := by
  obtain ⟨post, _⟩ := native_v6_icmp_routed_redirect inv now aged link p header offset room
    decode tail bound addressed
  exact ⟨post⟩

end StackGlue.Poll
