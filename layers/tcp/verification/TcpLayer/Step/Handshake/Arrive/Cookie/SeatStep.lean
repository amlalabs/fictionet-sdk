import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

/-!
# A non-SYN segment to a LISTEN row: the two runs of the confirm hook

`take_general` runs `open_cookie_listener` on the LISTEN row it found before
the row takes the segment (RFC 4987 §3.6). With a cookie key it either seats
the connection the cookie stood for (`OpenCookieListenerRun.seated`) or leaves
the host as it was. The two cases are stated here as the steps they prove:

* `ListenFront`: what `arrive_transport_listen_non_syn` reads (the relation,
  the segment, the LISTEN row `find_for` names, the take's answer).
* `ListenRun`: the front of the take, `take_general` on `s0` after the clock
  step, the row ticked into `s2`.
* `CookieSeatStep`: the seated case, the confirm seating the connection on
  the row: the step's obligation (`ArriveObl`).
* `ListenQuietStep`: every other case, the confirm leaving `s2` as it was.
* `cookieSeatStep_none`: without a key no confirmation is seated.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- What `arrive_transport_listen_non_syn` reads: the relation at `s`, a
non-SYN segment decoded from `dg`, the LISTEN row `row` that `find_for` names
at `at_`, and the answer of the take. -/
structure ListenFront (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn) : Prop where
  rel : TcpTopRel mem laws config key cookieKey s l h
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
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup)
  srcv_eq : segIn.facts.sourceValid =
    (!dg.source_directed_broadcast &&
      !dg.source_anycast &&
      !(netSwap (netOf net)).remoteGroup)
  net_pair : ∀ sp dp : UInt16,
    HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
      some (netSwap (netOf net))
  below_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
    .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)
  take_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
    (if ce then Tcp.take_with_ce mem s net bytes syns true now
     else Tcp.take mem s net bytes syns now) = ok (r, s') →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')

/-- The front of the take on the LISTEN row: the clock step to `eff`, the take
as `take_general` on `s0` (rows-equivalent to the clocked host), the segment
`sg` the row reads, and the row's tick, which leaves it open in `s2`. The
confirm hook runs on `s2` next. -/
structure ListenRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize)
    (eff : U64) (s0 s2 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg) : Prop where
  clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff })
  equiv : TcpRowsEquiv mem s0 { s with clock := eff }
  take : (if ce then Tcp.take_with_ce mem s net bytes syns true now
    else Tcp.take mem s net bytes syns now) = Tcp.take_general mem s0 net bytes syns ce eff
  seg : arrive.seg_of decoded (Slice.len bytes) = ok sg
  tick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2)

/-- **The seated step** (RFC 4987 §3.6): a non-SYN segment to a LISTEN row whose
confirm hook seats the connection the cookie stood for on the row (the fields
of `OpenCookieListenerRun.seated`, on `s2` at `eff`, mtu 0) meets the step's
obligation. The take then goes on with the seated SYN-RECEIVED row in
`{ s2 with rows := back (some (cookieSynAckSent seatedRow sent)) }`. -/
def CookieSeatStep (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg}
    {codec : cookie.CookieCodec} {row2 listener accepted seatedRow : conn.Conn Bf Rn}
    {ends : conn.Ends} {peerMss : U16} {back : Option (conn.Conn Bf Rn) → Rw} {free sent : U64},
    ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row →
    ListenRun mem s now net bytes syns ce decoded at_ eff s0 s2 sg →
    s2.cookies = some codec →
    TcpEffect.confirmBits sg.flags = arrive.ACK →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) →
    row2.incarnation.state = .Listen →
    ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
    cookie.Tcp.cookie_of mem s2 ends sg eff = ok (some peerMss) →
    TcpEffect.deviceMss ends.network 0#u32 ≠ 0#u64 →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some listener, back) →
    user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg) ends eff 0#u32 =
        ok accepted →
    conn.Conn.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieEdged accepted) = ok free →
    user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow →
    seatedRow.incarnation.send.iss + 1#u64 = ok sent →
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))

/-- **Every other step**: a non-SYN segment to a LISTEN row whose confirm hook
leaves the host as it was meets the step's obligation. -/
def ListenQuietStep (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg},
    ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row →
    ListenRun mem s now net bytes syns ce decoded at_ eff s0 s2 sg →
    cookie.Tcp.open_cookie_listener mem s2 at_ net decoded sg eff 0#u32 = ok s2 →
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))

/-- Without a key no confirmation is seated: the relation says the host has no
codec, and the clock step and the tick keep it. -/
theorem cookieSeatStep_none : CookieSeatStep none := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 sg codec row2 listener accepted seatedRow ends peerMss back free
    sent F R key2 _ _ _ _ _ _ _ _ _ _ _
  have tick := TcpLayerCookie.tick_row_for_take_cookies mem R.tick
  have equiv : s0.cookies = s.cookies := R.equiv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have noKey : s.cookies = none := TcpLayerTopInv.ClockInv.cookies_none_of F.rel.clock_inv rfl
  rw [tick, equiv, noKey] at key2
  cases key2

end TcpLayerCookieListenSplit
