import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Top.Glue.PollBareIpLoopbackUdpPrepare
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Lemmas.Host.IsDirect4
import AddressOctets
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # Routed bare-IP loopback: UDP prepare, IPv4 header and transmit plan

The routed versions of `PollBareIpLoopbackUdpPrepare` and
`PollBareIpLoopbackIpv4Header`: one queued datagram from the loopback address
`192.0.2.1` to the peer `198.51.100.7`. Native UDP prepare hands IP the exact
request; `Host.header_for` admits it through the next hop the installed route
rows give, and the bare-IP transmit plan takes the twenty-byte header. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem linkMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev ipm := ipMem R0 MB0
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address
private abbrev localIp := addresses.Address.V4 octets

/-- The peer `198.51.100.7` as the four octets a send names. -/
def routedPeerOctets : Array U8 4#usize := core.num.U32.to_be_bytes routedPeer4

/-- The header request of a prepared datagram from the loopback address to
the peer, with the UDP header length included. -/
def routedUdpHeader (len : Usize) : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) :=
  { len
    least := 0#usize
    requested :=
      { source := localIp, destination := .V4 routedPeerOctets, protocol := PROTOCOL, tos := 0#u8
        hop_limit := none, df_mode := .Want, options := (), payload := UScalar.cast .U32 len
        receiver_limit := none, initializing := false } }

/-- IP's header answer for a send through the next hop `hop`: twenty header
bytes, `bytes` in all. -/
def routedFrameHeader (hop bytes : U32) : layer.Header (fictionet_interface_packets.Frame U32) :=
  { len := 20#usize
    least := 0#usize
    requested := { next_hop := .V4 (core.num.U32.to_be_bytes hop), bytes, tos := 0#u8 } }

/-- The routed host as the poll's send sees it: the loopback address, the
standard configuration with the default gateway, installed routes, no cached
route, no redirect, no path MTU, and the native next hop `hop` for the peer. -/
structure RoutedHostReady (h : StackHost R0 MB0) (hop : U32) : Prop where
  addressCount : h.v4_len = 1#usize
  address : h.v4.val[0]? = some bareIpLoopbackCidr
  config : h.config = { initStackIpConfig 1500#usize true with gateway4 := routedDefault4 }
  lastRoute : h.last4 = (0#u32, none)
  noRedirect : h.redirect4_set = false
  routesOn : h.routes4_len = 2#usize
  noPmtu : h.has_pmtu4 = false
  payloadLimit : h.payload_max.1 = 1480#u32
  route : fictionet_layer_ip.Host.next_hop4_for_at ipm h bareIpLoopbackCidr.address routedPeer4 0#u8 h.now = ok (some hop)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Native UDP prepare selects the bound sending row and supplies the exact
source, the peer, the UDP length and the per-packet options to IP. -/
theorem routed_loopback_udp_prepare (u : AppVecUdpState) (a b : Row)
    (m : Meta) (met : Slice Meta) (pay : Slice U8) (now : U64)
    (rows : u.rows.slice.val = [a, b]) (emptyB : b.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (noError : u.send_error = none) (idle : u.deferred_at = core.num.U64.MAX)
    (source : u.source4 = bareIpLoopbackCidr.address)
    (sizes : u.size4_max = 1480#usize ∧ u.size6_max = 1460#usize)
    (port : U16) (held : m.entry = .Outbound port .Held 0#u8 none .Want)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (remote : m.remote = .V4 routedPeerOctets) (lenBound : m.len.val ≤ 1472) :
    ∃ len : Usize,
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some (routedUdpHeader len), { u with chosen := 0#usize }) := by
  have sendA : a.tx.len > 0#usize := by
    change 0 < a.tx.len.val
    simp [view.len]
  have chosen := bare_ip_loopback_next_sender u a b rows sendA emptyB
  have rowA := owned_udp_layer_row_at u 0#usize a (by rw [rows]; rfl)
  have head : Udp.first mem u 0#usize = ok (some m) :=
    (UdpLayerSim.first_effect mem u 0#usize (some m)).2
      (.socket rowA (UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view))
  have fits : fits_family (.V4 routedPeerOctets) m.len u.size4_max u.size6_max = ok true := by
    rw [← remote, sizes.1, sizes.2]
    exact bare_ip_loopback_ipv4_fits m _ remote lenBound
  have src := bare_ip_loopback_resolve_ipv4 m u.source4 u.source6 localAddr source
  have room : HEADER.val + m.len.val ≤ Usize.max := by
    rw [UdpLayerSend.header_val]
    scalar_tac
  obtain ⟨len, add, exactLen⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) room)
  have lenValue : len.val = 8 + m.len.val := by rw [exactLen, UdpLayerSend.header_val]
  have wireLen : fictionet_interface_datagrams.length len = ok (UScalar.cast .U32 len) := by
    unfold fictionet_interface_datagrams.length
    have max32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      rw [top, Nat.mod_eq_of_lt (by scalar_tac)]
    have bounded : ¬ len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < len.val
      omega
    simp only [lift, Std.bind_ok, bounded, ↓reduceIte]
  refine ⟨len, lenValue, ?_⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  simp [noError, idle, chosen, head, unspecified_source, Udp.sendable, held, fits, src,
    add, send_of, remote, wireLen, routedUdpHeader]

#print axioms routed_loopback_udp_prepare

section Ip

open fictionet_layer_ip

private theorem entry_prefix (h : StackHost R0 MB0) (hop : U32) (ready : RoutedHostReady h hop) :
    (h.v4.to_slice.val.take h.v4_len.val) = [bareIpLoopbackCidr] := by
  rw [ready.addressCount, Array.val_to_slice]
  have head := ready.address
  cases val : h.v4.val with
  | nil => simp [val] at head
  | cons first rest =>
    rw [val] at head
    have eq : first = bareIpLoopbackCidr := Option.some.inj head
    simp [eq]

private theorem loopback_holds (h : StackHost R0 MB0) (hop : U32) (ready : RoutedHostReady h hop) :
    Host.holds4 ipm h bareIpLoopbackCidr.address = ok true := by
  have length : h.v4_len.val ≤ h.v4.to_slice.length := by
    rw [ready.addressCount, Slice.length, Array.val_to_slice, h.v4.property]
    decide
  obtain ⟨b, run, checked⟩ := Library.ok_of_spec
    (IpLayerHost.holds4_spec ipm h h.v4.to_slice rfl length bareIpLoopbackCidr.address)
  rw [entry_prefix h hop ready] at checked
  exact run.trans (congrArg ok (by simpa using checked))

/-- The peer's first octet, `198`. -/
theorem routed_peer_first_byte : (routedPeer4 >>> 24#i32 : Result U32) = ok 198#u32 := by
  obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec routedPeer4 24#i32 (by decide) (by decide))
  have eq : v = 198#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
  rwa [eq] at run

/-- On the routed host, IP admits the prepared UDP request to the peer and
answers with a twenty-byte IPv4 header toward the next hop `hop`. -/
theorem routed_loopback_ipv4_header (ip : StackEffect.StackIp R0 MB0) (hop : U32)
    (ready : RoutedHostReady ip.host hop) (len : Usize) (fits : len.val ≤ 1480) :
    ∃ bytes : U32,
      bytes.val = 20 + len.val ∧
      Host.header_for ipm ip.host (routedUdpHeader len).requested = ok (.Now (routedFrameHeader hop bytes)) ∧
      (ipLayer R0 MB0).header ip (routedUdpHeader len).requested =
        ok (.Now (routedFrameHeader hop bytes), ip) := by
  let req := (routedUdpHeader len).requested
  have payloadValue : req.payload.val = len.val := by
    change (UScalar.cast .U32 len).val = len.val
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have room : (20#u32 : U32).val + req.payload.val ≤ U32.max := by
    rw [payloadValue]
    scalar_tac
  obtain ⟨bytes, add, value⟩ := Library.ok_of_spec
    (U32.add_spec (x := 20#u32) (y := req.payload) room)
  let hopAddress : addresses.Address := .V4 (core.num.U32.to_be_bytes hop)
  let header := routedFrameHeader hop bytes
  have v4Len : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have wireLen : fictionet_interface_datagrams.length v4.HEADER = ok 20#u32 := by
    rw [v4Len]
    unfold fictionet_interface_datagrams.length
    have small : ¬ 20#usize > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < 20
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      rw [UScalar.cast_val_eq, top, Nat.mod_eq_of_lt (by scalar_tac)]
      decide
    simp only [lift, Std.bind_ok, small, ↓reduceIte]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  have within : ¬ req.payload > 1480#u32 := by
    change ¬ 1480 < req.payload.val
    rw [payloadValue]
    omega
  have fromRoute : header_to req v4.HEADER 1480#u32 (some hopAddress) = ok (.Now header) := by
    unfold header_to
    simp only [within, ↓reduceIte, wireLen, Std.bind_ok, add]
    rw [v4Len]
    rfl
  have limit : Host.payload_max4 ipm ip.host routedPeer4 = ok 1480#u32 := by
    unfold Host.payload_max4
    simp only [ready.noPmtu, Bool.false_eq_true, ↓reduceIte]
    change ok ip.host.payload_max.1 = _
    exact congrArg ok ready.payloadLimit
  have df : Host.send_df4 ipm ip.host req.df_mode routedPeer4 = ok .Set := by
    rw [IpEffect.send_df4_eq]
    change (if ip.host.has_pmtu4 then _ else _) = _
    rw [ready.noPmtu]
    rfl
  have header4 : Host.header4 ipm ip.host req bareIpLoopbackCidr.address routedPeer4
      (some hopAddress) = ok (.Now header) :=
    IpEffect.header4_now ipm limit fromRoute (.inl df)
  have ttl : IpEffect.ttl4 ip.host req ≠ 0#u8 := by
    change ip.host.config.hop_limit ≠ _
    rw [ready.config]
    decide
  have cacheEmpty : IpEffect.cachedHop4 ip.host.last4 routedPeer4 = none := by
    rw [ready.lastRoute]
    rfl
  have sourceValue : core.num.U32.from_be_bytes octets = bareIpLoopbackCidr.address :=
    AddressOctets.u32_from_to _
  have peerValue : core.num.U32.from_be_bytes routedPeerOctets = routedPeer4 :=
    AddressOctets.u32_from_to _
  have nextHop : addresses.Address.v4 hop = ok hopAddress := by
    simp [addresses.Address.v4, lift, hopAddress]
  have hostHeader : Host.header_for ipm ip.host req = ok (.Now header) := by
    apply IpEffect.header_for_of_run
    refine .held (s := octets) (d := routedPeerOctets) (top := 192#u32) rfl rfl ttl ?_ (by decide) ?_ ?_
    · rw [sourceValue]
      exact bare_ip_loopback_addr4_first_byte
    · rw [sourceValue]
      exact loopback_holds ip.host hop ready
    · rw [sourceValue, peerValue]
      exact .routed routed_peer_first_byte (by decide) (by decide)
        (.lookup (.inr cacheEmpty) ready.route) (.some nextHop) header4
  refine ⟨bytes, by rw [value, payloadValue]; rfl, hostHeader, ?_⟩
  change (do let send ← Host.header_for ipm ip.host req; ok (send, ip)) = _
  exact thenOk hostHeader rfl

/-- The native bare-IP transmit plan for the datagram to the peer: an exact
twenty-byte IP header and frame extent. -/
theorem routed_loopback_udp_plan (s : Stack R0 MB0) (udp : AppVecUdpState) (hop : U32)
    (ready : RoutedHostReady s.ip.host hop) (len : Usize) (fits : len.val ≤ 1480)
    (prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem udp s.last_now =
      ok (some (routedUdpHeader len), { udp with chosen := 0#usize })) :
    ∃ total : Usize, total.val = 20 + len.val ∧
      tx.Stack.prepare_udp_ip mem s udp =
        ok (.Emit ⟨20#usize, total, (routedUdpHeader len).requested⟩,
          { s with turn := .Second }, { udp with chosen := 0#usize }) := by
  obtain ⟨bytes, _, ipHeader, _⟩ := routed_loopback_ipv4_header s.ip hop ready len fits
  have support : fictionet_layer_link.Link.supports_family linkMem s.link (.V4 routedPeerOctets) = ok true := by
    rw [LinkEffect.supports_family_eq]
  have txHeader : tx.Stack.tx_ip_header { s with turn := .Second } (routedUdpHeader len).requested =
      ok (.Now (routedFrameHeader hop bytes)) := by
    unfold tx.Stack.tx_ip_header
    exact thenOk support (thenOk ipHeader rfl)
  obtain ⟨total, add, exactLen⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 20#usize) (y := len) (by scalar_tac))
  refine ⟨total, exactLen, ?_⟩
  unfold tx.Stack.prepare_udp_ip
  simp only [prepare, Std.bind_ok, Std.uncurry_apply_pair, txHeader]
  change (do let total' ← 20#usize + len; _) = _
  exact thenOk add rfl

end Ip

#print axioms routed_loopback_ipv4_header
#print axioms routed_loopback_udp_plan

end StackGlue.Poll
