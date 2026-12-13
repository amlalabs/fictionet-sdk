import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep

/-!
# A non-SYN segment to a LISTEN row: the two runs of the confirm hook

`take_general` runs `open_cookie_listener` on the LISTEN row it found before
the row takes the segment (RFC 4987 §3.6). With a cookie key it either seats
the connection the cookie stood for (`OpenCookieListenerRun.seated`) or leaves
the host as it was. The two cases:

* `ListenFront`: what `arrive_transport_listen_non_syn` reads (the relation,
  the segment, the LISTEN row `find_for` names, the take's answer).
* `ListenRun`: the front of the take, `take_general` on `s0` after the clock
  step, the row ticked into `s2`.
* The seated case is `CookieSeatStep`
  (`TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep`), stated from after the
  lookup and the tick, so that it serves this step and every step whose first
  row closed in its tick before the second lookup named a listener.
* `ListenQuietStep`: every other case, the confirm leaving `s2` as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- What `arrive_transport_listen_non_syn` reads: the relation at `s`, a
non-SYN segment decoded from `dg`, the LISTEN row `row` that `find_for` names
at `at_`, and the answer of the take. -/
structure ListenFront (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn) : Prop where
  rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h
  net_of : network_of srcA dstA = ok (some net)
  dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  syns_eq : syns_of dg = ok syns
  ign : syn_ignored decoded.fields.flags syns net = ok false
  find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
    ok (some at_)
  slot : SlotSome mem s at_ row
  lis : row.state = .Listen
  non_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
    seg.header.flags.syn = false ∨ seg.header.flags.fin = true
  not_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    s.owed_len.val < ((owedLaw laws).view s.owed).length
  rec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg)
  seg_hdr : seg.header =
    { srcPort := UInt16.ofNat decoded.fields.source_port.val
      dstPort := UInt16.ofNat decoded.fields.destination_port.val
      seq := UInt32.ofNat decoded.fields.sequence.val
      ack := UInt32.ofNat decoded.fields.acknowledgment.val
      dataOffset := decoded.fields.data_offset.val
      reserved := decoded.fields.reserved.val
      flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
      window := UInt16.ofNat decoded.fields.window.val
      checksum := UInt16.ofNat decoded.fields.checksum.val
      urgent := UInt16.ofNat decoded.fields.urgent.val }
  bytes_eq : segIn.bytes = tcpOcts bytes.val
  loc_eq : segIn.ip.localAddress = tcpToAddr dstA
  not_broadcast : segIn.facts.broadcastDestination = false
  bcast_eq : segIn.facts.broadcastDestination =
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup)
  srcv_eq : segIn.facts.sourceValid =
    ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
      !(netSwap (netOf net)).remoteGroup)
  net_pair : ∀ sp dp : UInt16,
    HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
      some (netSwap (netOf net))
  below_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
    .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)
  take_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
    Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')

/-- The front of the take on the LISTEN row: the clock step to `eff`, the take
as `take_general` on `s0` (rows-equivalent to the clocked host), the segment
`sg` the row reads, and the row's tick, which leaves it open in `s2`. The
confirm hook runs on `s2` next. -/
structure ListenRun (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : Aeneas.Std.U32) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize)
    (eff : U64) (s0 s2 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg) : Prop where
  clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff })
  equiv : TcpRowsEquiv mem s0 { s with clock := eff }
  take : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (r, final) →
    Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final)
  seg : arrive.seg_of decoded (Slice.len bytes) = ok sg
  tick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2)

/-- **Every other step**: a non-SYN segment to a LISTEN row whose confirm hook
leaves the host as it was meets the step's obligation. -/
def ListenQuietStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg},
    ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row →
    ListenRun mem deviceMtu s now net bytes syns ce decoded at_ eff s0 s2 sg →
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg syns eff deviceMtu = ok s2 →
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg syns eff 0#u32 = ok s2 →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

end TcpLayerCookieListenSplit
