import StackProofs.Top.Glue.PollRoutedLoopbackUdpHeader
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.Sim.Ready
import Ipv4Write
import CallTime

/-! # Routed bare-IP loopback: UDP emit and IPv4 wrap

The routed versions of `PollBareIpLoopbackUdpEmit` and
`PollBareIpLoopbackIpv4Wrap`. The native UDP emit writes the queued datagram
to the peer with the checksum over `192.0.2.1 -> 198.51.100.7`; the native IPv4
wrap writes the atomic IPv4 header in front of it. With routes installed the
wrap's `cache_hop4` keeps no cached route. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerRfc
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)
open FictionetSpec.Ip
open scoped UdpLayerRfc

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
private abbrev addr := bareIpLoopbackCidr.address
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

/-- IPv4 pseudo-header addresses for the native UDP checksum from the
loopback address to the peer. -/
def routedUdpAddresses : Udp.IpAddrs :=
  let source := octs octets.val
  let peer := octs routedPeerOctets.val
  have four : source.length = 4 := by rw [octs_length]; exact octets.property
  have peerFour : peer.length = 4 := by rw [octs_length]; exact routedPeerOctets.property
  .v4 source peer four peerFour

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- The actual UDP emit on the prepared first row writes a valid wire
datagram to the peer with exact ports and payload. It consumes the entry,
resets the selection and advances the sending turn. -/
theorem routed_loopback_udp_emit (u : AppVecUdpState) (a b : Row)
    (m : Meta) (met : Slice Meta) (pay out : Slice U8) (len : Usize) (now : U64)
    (rows : u.rows.slice.val = [a, b]) (chosen : u.chosen = 0#usize)
    (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (source : u.source4 = bareIpLoopbackCidr.address)
    (sourcePort : U16) (held : m.entry = .Outbound sourcePort .Held 0#u8 none .Want)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8)) (remote : m.remote = .V4 routedPeerOctets)
    (length : len.val = 8 + m.len.val) (room : out.length = len.val) (fits : len.val ≤ 1480) :
    ∃ (u' : AppVecUdpState) (a' : Row) (wire : Slice U8),
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now out =
        ok (u', wire) ∧
      u'.rows.slice.val = [a', b] ∧ a'.tx.len = 0#usize ∧ a'.rx = a.rx ∧
      a' = { a with tx := a'.tx } ∧
      u' = { u with rows := u'.rows, chosen := core.num.Usize.MAX, turn := 1#usize } ∧
      wire.length = len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := routedUdpAddresses }
        ⟨sourcePort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  have readA : u.rows.slice.val[(0#usize : Usize).val]? = some a := by rw [rows]; rfl
  have rowA := owned_udp_layer_row_at u 0#usize a readA
  have edit := owned_udp_layer_row_mut u.rows 0#usize a readA
  have front := UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view
  have head : Udp.first mem { u with chosen := core.num.Usize.MAX } 0#usize = ok (some m) :=
    (UdpLayerSim.first_effect mem _ 0#usize (some m)).2 (.socket rowA front)
  have boots : Udp.first_boots mem { u with chosen := core.num.Usize.MAX } 0#usize = ok false := by
    unfold Udp.first_boots
    rw [head, Std.bind_ok]
    apply UdpLayerSim.boots_false_of
    simp [unspecified_source, held]
  have resolved := bare_ip_loopback_resolve_ipv4 m u.source4 u.source6 localAddr source
  have count : a.tx.len = 1#usize := UScalar.eq_of_val_eq view.len
  have nonempty : a.tx.len ≠ 0#usize := by rw [count]; decide
  have metadata : met.val[a.tx.start.val]'view.start = m := by
    have atStart := view.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, List.getElem?_eq_getElem view.start, Option.some.injEq] at atStart
    exact atStart
  have dataFits : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.mpr ⟨m, by simp, rfl⟩)
  have options : Meta.options m = ok 0#usize := by
    simp [UdpQueue.options_eq, UdpQueue.optionsOf, held]
  obtain ⟨body, frontData, bodyOctets⟩ := front_data_spec metaRead metaWrite payloadRead payloadWrite
    a.tx met pay view.hmeta view.hpay nonempty view.start (by rw [metadata]; exact dataFits)
    (by rw [metadata]; exact options)
  have bodyBytes : body.val = UdpQueue.octetsOf pay.val m := by
    rw [bodyOctets, metadata]
    rfl
  have bodyLength : body.length = m.len.val := by
    change body.val.length = _
    rw [bodyBytes, UdpQueue.octetsOf, List.length_take, List.length_drop]
    have : m.offset.val + m.len.val ≤ pay.val.length := dataFits
    omega
  have lenRun : HEADER + m.len = ok len :=
    StackDifftest.usize_add_eq HEADER m.len len (by rw [UdpLayerSend.header_val, length])
  have outSize : out.len = len := UScalar.eq_of_val_eq room
  obtain ⟨q, pop, after⟩ := UdpQueue.pop_view metaRead metaWrite payloadRead payloadWrite view
  have popped : Queue.pop_front metaRead metaWrite payloadRead payloadWrite a.tx = ok q := by
    rw [UdpQueue.pop_front_eq_pop metaRead metaWrite payloadRead payloadWrite a.tx nonempty, pop]
  let a' : Row := { a with tx := q }
  let u' : AppVecUdpState := { u with
    rows := alloc.vec.Vec.mk (u.rows.slice.set_opt 0#usize (some a'))
    chosen := core.num.Usize.MAX
    turn := 1#usize }
  have updatedRows : u'.rows.slice.val = [a', b] := by
    change (u.rows.slice.set_opt 0#usize (some a')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  obtain ⟨encoded, wire⟩ := begin_copy_seal_rfc (.V4 octets routedPeerOctets) routedUdpAddresses
    ⟨rfl, rfl⟩ sourcePort m.port len body out (by rw [length, bodyLength]) room (by omega)
  have frameLength : encoded.out2.length = len.val := by
    change encoded.out2.val.length = _
    rw [← octs_length encoded.out2.val, wire.octets, Udp.layout_eq, List.length_append, Udp.length_headerBytes,
      octs_length]
    change 8 + body.length = len.val
    rw [bodyLength, length]
  have frameData : encoded.out2.val.drop 8 = UdpQueue.octetsOf pay.val m := by
    apply octs_inj
    rw [List.map_drop, wire.octets, Udp.layout_eq]
    change List.drop Udp.headerLen _ = _
    rw [List.drop_left' (Udp.length_headerBytes _), bodyBytes]
  have correct : Udp.Encodes { addrs := routedUdpAddresses }
      ⟨sourcePort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs encoded.out2.val) := by
    rw [← bodyBytes]
    exact wire.encodes
  refine ⟨u', a', encoded.out2, ?_, updatedRows, UScalar.eq_of_val_eq after.len, rfl, rfl, rfl,
    frameLength, frameData, correct⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  rw [chosen]
  simp [u', a', lift, boots, edit, front, lenRun, outSize, held, resolved, frontData,
    remote, wire.begin_ok, wire.tail_ok, wire.copy_ok, wire.seal_ok, popped,
    StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]

#print axioms routed_loopback_udp_emit

section Ip

open fictionet_layer_ip

private theorem source_top16 : addr >>> 16#i32 = ok 49152#u32 := by
  obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec addr 16#i32 (by decide) (by decide))
  have eq : v = 49152#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
  rwa [eq] at run

/-- With routes installed, the wrap's route cache step keeps no cached route. -/
private theorem cache_routed_hop (h : StackHost R0 MB0) (noRedirect : h.redirect4_set = false)
    (routesOn : h.routes4_len = 2#usize) :
    Host.cache_hop4 ipm h addr routedPeer4 0#u8 =
      ok { h with last4 := (0#u32, none), last4_until := core.num.U64.MAX } := by
  have notSimple : (h.routes4_len = 0#usize) = False := by rw [routesOn]; simp
  unfold Host.cache_hop4
  simp [noRedirect, bare_ip_loopback_addr4_first_byte, source_top16, notSimple]

/-- The native IPv4 wrap writes the atomic IPv4 packet to the peer over the
already serialized UDP payload, preserving every UDP byte, and keeps no cached
route. -/
theorem routed_loopback_ipv4_wrap (ip : StackEffect.StackIp R0 MB0) (hop : U32)
    (ready : RoutedHostReady ip.host hop) (now : U64) (len : Usize) (out : Slice U8)
    (fits : 20 ≤ out.length ∧ out.length ≤ 65535) :
    ∃ (ip' : StackEffect.StackIp R0 MB0) (frame : Slice U8) (packet : Ipv4Datagram),
      (ipLayer R0 MB0).wrap ip now (routedUdpHeader len).requested out = ok (ip', frame) ∧
      ip' = { ip with host := { ip.host with
        now := max (Machines.callNow now) ip.host.now
        last4 := (0#u32, none)
        last4_until := core.num.U64.MAX } } ∧
      frame.length = out.length ∧ frame.val.drop 20 = out.val.drop 20 ∧
      Ipv4Encodes packet (octs frame.val) ∧ packet.header.ihl.toNat = 5 ∧
      packet.header.totalLength.toNat = out.length ∧ packet.header.df = true ∧
      packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
      packet.header.ttl.toNat = 64 ∧ packet.header.protocol.toNat = PROTOCOL.val ∧
      packet.header.src.toNat = addr.val ∧ packet.header.dst.toNat = routedPeer4.val ∧
      packet.payload = octs (out.val.drop 20) := by
  let eff := max (Machines.callNow now) ip.host.now
  let base : StackHost R0 MB0 := { ip.host with now := eff }
  let h : StackHost R0 MB0 := { base with last4 := (0#u32, none), last4_until := core.num.U64.MAX }
  have cache : Host.cache_hop4 ipm base addr routedPeer4 0#u8 = ok h :=
    cache_routed_hop base ready.noRedirect ready.routesOn
  have df : Host.send_df4 ipm h .Want routedPeer4 = ok .Set := by
    rw [IpEffect.send_df4_eq]
    change (if ip.host.has_pmtu4 then _ else _) = _
    rw [ready.noPmtu]
    rfl
  let bits : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := 0#u8
      identification := 0#u16
      dont_fragment := true
      ttl := 64#u8
      protocol := PROTOCOL
      source := addr
      destination := routedPeer4 }
  obtain ⟨⟨flag, frame⟩, written, fields⟩ :=
    Library.ok_of_spec (Ipv4Write.ipv4_header_write out bits)
  have success : flag = true := by
    cases flag
    · exact (fields.2 fits).elim
    · rfl
  subst flag
  obtain ⟨_, _, sameLength, sameBody, packet, encoded, ihl, total, _, _, _, flag, mf, off, ttl, proto,
    src, dst, _, payload⟩ := fields
  have byteBody : frame.val.drop 20 = out.val.drop 20 := by
    apply UdpLayerRfc.octs_inj
    rw [List.map_drop, List.map_drop]
    exact sameBody
  refine ⟨{ ip with host := h }, frame, packet, ?_, rfl, sameLength, byteBody, encoded,
    ihl, total, flag, mf, off, ttl, proto, src, dst, ?_⟩
  · have timestamp : (if Machines.callNow now > ip.host.now then ok (Machines.callNow now)
        else ok ip.host.now) = ok eff := by
      by_cases later : ip.host.now < Machines.callNow now
      · simp only [eff, later, ↓reduceIte, max_eq_left (le_of_lt later)]
      · simp only [eff, later, ↓reduceIte, max_eq_right (not_lt.mp later)]
    have defaultTtl : ip.host.config.hop_limit = 64#u8 := by rw [ready.config]; rfl
    have readAddr : core.num.U32.from_be_bytes octets = addr := AddressOctets.u32_from_to _
    have readPeer : core.num.U32.from_be_bytes routedPeerOctets = routedPeer4 := AddressOctets.u32_from_to _
    have differs : (0#u32 : U32) ≠ routedPeer4 := by
      unfold routedPeer4
      decide
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap ipm ip now
      (routedUdpHeader len).requested out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    simp only [Machines.call_time_eq, Std.bind_ok, Std.uncurry_apply_pair, timestamp,
      routedUdpHeader, lift, readAddr, readPeer, ready.lastRoute, bne_iff_ne, defaultTtl]
    rw [ite_eq_left differs, ← ready.lastRoute]
    exact thenOk cache (thenOk df (thenOk written rfl))
  · simpa only [List.map_drop] using payload

end Ip

#print axioms routed_loopback_ipv4_wrap

end StackGlue.Poll
