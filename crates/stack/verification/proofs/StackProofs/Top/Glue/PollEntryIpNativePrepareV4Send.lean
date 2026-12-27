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
  ids : IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h')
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
    ids := sent.ids hinv.owed hinv.routed.ident4Key hinv.nowBelowMax
    outcome := sent.outcome.imp (fun ⟨none_, _, why⟩ =>
      ⟨none_, why.imp_right (.imp_left fun no : hop = none => no ▸ hnh_at)⟩) ?_ }⟩
  rintro ⟨nh, f, out, one, next, frame, _⟩
  exact ⟨nh, f, out, one, next, frame.next_hop, frame.length_eq, frame.tos, frame.carries, frame.unfragmented,
    frame.tos_zero, frame.ttl_eq, frame.protocol_icmp, frame.src_eq, frame.dst_eq, frame.payload_encodes,
    frame.ihl_eq, frame.total_length_eq⟩

end NativePrepareV4Send


end StackGlue.Poll
