import IpLayer.Top.Error4.Send
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4

/-! Native IPv4 Time Exceeded source selection and frame construction over the
full `68..65535` device MTU range (`IpNativeEvolvedInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareV4Send

variable {R MB : Usize}

/-- `Host.next_hop4_for` gives the address of the router `Host.next_hop4_for_at` finds at the host's time. -/
theorem next_hop4_for_of_at {s : StackDriven.IpState R MB} {from_ to_ : U32} {tos : U8} {hop : Option U32}
    (run : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ tos s.host.now = ok hop) :
    Host.next_hop4_for (ipMem R MB) s.host from_ to_ tos =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) := by
  unfold Host.next_hop4_for; rw [run, bind_ok]
  cases hop with
  | none => rfl
  | some nh => simp only [Option.map_some, (addrOf_v4 nh).1, bind_ok]

/-- `v4.cut_to_fit` gives the part of an error's quote that is sent, and it fits the host's MTU. -/
theorem native_cut_to_fit {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {host : StackHost R MB} (cfgEq : host.config = c) (cfgOk : RoutedConfigOk c e4 e6 g4 g6)
    {quote : Slice U8} (short : 28 + quote.length ≤ 65535) :
    ∃ data, v4.cut_to_fit host.config.mtu quote = ok data ∧ IpLayerTop.QuoteSent c.mtu.val quote data ∧
      28 + data.length ≤ c.mtu.val := by
  rw [cfgEq]
  exact IpLayerTop.cut_to_fit_sent (by have := (nativeConfigOk_mtu4_ge_68 cfgOk).1; omega) short

/-- Postcondition of `v4.send` for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across all `68..65535` MTUs, for the part `data` of the quote `quote` that fits. -/
structure NativeV4SendPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (quote data : Slice U8)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) (.V4TimeExceeded 1#u8) data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  limit_eq : h'.limit = s.host.limit
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧
      ConfiguredHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now from_ to_ 0#u8 (some nh) ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val quote out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload)

/-- What `v4.send` leaves, from any source, when the host's next hop is `hop`. -/
structure NativeV4IcmpSendHopPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8) (meaning : Icmp4Message)
    (hop : Option U32)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) msg data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  limit_eq : h'.limit = s.host.limit
  limit4_eq : h'.limit4 = s.host.limit4
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧ (c.mtu.val < 28 + data.length ∨
      Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧ hop = some nh ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val whole out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes meaning out.payload ∧ out.header.ihl.toNat = 5 ∧
      out.header.totalLength.toNat = 28 + whole.length)

/-- Native IPv4 ICMP transmit path (`v4.send`) from any source, over `IpNativeEvolvedInv`
for Echo Reply, Destination Unreachable, and Time Exceeded. -/
theorem native_v4_icmp_send_hop
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8)
    (sent : IpLayerTop.QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire whole.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
            v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    {hop : Option U32}
    (hnh_at : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok hop) :
    ∃ h' owe, NativeV4IcmpSendHopPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg whole data meaning hop h' owe := by
  obtain ⟨mtu_ge, mtu_le⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨h', owe, sent⟩ := v4_send_hop hinv.memLaws hinv.cfgEq (by omega) mtu_le hinv.owed hinv.icmpSizeMtu
    hinv.icmpCountHalf from_ to_ msg sent meaning message hquote_ok hfit_u32 (next_hop4_for_of_at hnh_at)
  refine ⟨h', owe, {
    run := sent.run
    now_eq := by rw [sent.kept]
    want_wake_eq := by rw [sent.kept]
    limit_eq := by rw [sent.kept]
    limit4_eq := by rw [sent.kept]
    last6_eq := by rw [sent.kept]
    last6_until_eq := by rw [sent.kept]
    pmtu6_eq := by rw [sent.kept]
    has_pmtu6_eq := by rw [sent.kept]
    path_mtu_entries_eq := by rw [sent.kept]
    payload_max_eq := by rw [sent.kept]
    config_eq := by rw [sent.kept]
    redir_eq := by rw [sent.kept]; rfl
    icmp_count_eq := sent.count
    icmp_len_le := sent.len_le hinv.owed
    owe_size := fun f member => (sent.frame.2 f member).1.le
    inv := .of_routed (sent.routed_inv hinv.routed) (by rw [sent.kept]; exact hinv.six.held_assigned)
    outcome := sent.outcome.imp (.imp_right (.imp_right (.imp_left fun no : hop = none => no ▸ hnh_at))) ?_ }⟩
  rintro ⟨nh, f, out, one, next, frame⟩
  exact ⟨nh, f, out, one, next, frame.next_hop, frame.length_eq, frame.tos, frame.carries, frame.unfragmented,
    frame.tos_zero, frame.ttl_eq, frame.protocol_icmp, frame.src_eq, frame.dst_eq, frame.payload_encodes,
    frame.ihl_eq, frame.total_length_eq⟩

/-- Native IPv4 response send with the message and payload encoding carried
through to the queued frame. -/
structure NativeV4IcmpSendPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8) (meaning : Icmp4Message)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) msg data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  limit_eq : h'.limit = s.host.limit
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧ (c.mtu.val < 28 + data.length ∨
      Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧
      ConfiguredHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now from_ to_ 0#u8 (some nh) ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val whole out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes meaning out.payload ∧ out.header.ihl.toNat = 5 ∧
      out.header.totalLength.toNat = 28 + whole.length)

/-- The native IPv4 transmit path for Echo Reply, Destination Unreachable
and Time Exceeded uses the same MTU, first-hop and queue checks. -/
theorem native_v4_icmp_send_spec
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8)
    (sent : IpLayerTop.QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire whole.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
            v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4IcmpSendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg whole data meaning h' owe := by
  obtain ⟨hop, configured, routed⟩ := hinv.next_hop4_lookup from_ to_ 0#u8 s.host.now own
  obtain ⟨h', owe, post⟩ :=
    native_v4_icmp_send_hop hinv from_ to_ msg whole data sent meaning message hquote_ok hfit_u32 routed
  refine ⟨h', owe, { post with outcome := post.outcome.imp_right ?_ }⟩
  rintro ⟨nh, f, out, one, rfl, rest⟩
  exact ⟨nh, f, out, one, configured, rest⟩

/-- Native `v4.send` specification for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across the full `68..65535` device MTU range. -/
theorem native_v4_send_time_exceeded_spec
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (quote data : Slice U8) (sent : IpLayerTop.QuoteSent c.mtu.val quote data)
    (fits : 28 + data.length ≤ c.mtu.val)
    (hquote_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
      v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val))
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4SendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ quote data h' owe := by
  have hmtu_hi := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).2
  obtain ⟨h', owe, result⟩ := native_v4_icmp_send_spec hinv from_ to_ (.V4TimeExceeded 1#u8) quote data sent
    (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ hquote_ok
    (by have : (65535 : Nat) ≤ Usize.max := by clear * -; scalar_tac
        omega) own
  cases result with
  | mk run nowEq wake limit last6 last6Until pmtu6 hasPmtu6 pathEntries payloadMax
      cfg redir count len oweSize inv outcome =>
    refine ⟨h', owe, ⟨run, nowEq, wake, limit, last6, last6Until, pmtu6, hasPmtu6, pathEntries,
      payloadMax, cfg, redir, count, len, oweSize, inv, ?_⟩⟩
    rcases outcome with empty | ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
      whole, wireTos, ttl, protocol, source, dest, icmp, _, _⟩
    · exact Or.inl ⟨empty.1, empty.2.resolve_left (by omega)⟩
    · exact Or.inr ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
        whole, wireTos, ttl, protocol, source, dest, icmp⟩

end NativePrepareV4Send

#print axioms native_v4_icmp_send_spec
#print axioms native_v4_send_time_exceeded_spec

end StackGlue.Poll
