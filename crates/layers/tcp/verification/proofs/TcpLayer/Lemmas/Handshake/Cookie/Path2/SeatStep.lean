import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes

/-!
# The seated cookie step, from after the lookup and the tick

`takeGeneral` (`crates/layers/tcp/src/lib.rs`, `takeGeneral`) steps the
clock, looks the segment's pair up (`find_for`), ticks the row it found
(`tick_row_for_take`) and, when the tick closed that row, looks the pair up a
second time. Only then does it run the confirm hook `open_cookie_listener` on
the row the lookup named (RFC 4987 §3.6). So a confirmation is seated on a
LISTEN row in the same call in which the pair's old row was closed by its own
timer, as well as on a LISTEN row the first lookup named.

The seated step is stated from that point, once for both:

* `ListenLookup`: the lookup that named the slot: the first lookup with the
  tick leaving the row open (`kept`), or the first lookup's row closed in its
  tick and the second lookup (`moved`). `TcpLayerTakeGeneral.Found.row` and
  `Found.moved`.
* `SeatFront`: the relation at the host `after` the tick left, with the log
  `l ++ events` it left (`events` the tick's own events, `[]` or the clock
  tick's), the LISTEN row at the slot, which takes the segment (no row of
  `after` holds its connection), and what the arrival reads of the datagram.
* `SeatedRun`: the fields of `OpenCookieListenerRun.seated` on `after`.
* `SeatOut`: what the step gives: the take's run, the relation at the host it
  left with the arrival's events, their timing, and the records step from a
  witness of `after`.
* `CookieSeatStep`: the seated case meets `SeatOut`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- The lookup of `takeGeneral` on the clocked host `clocked` that named
slot `at_` of the host `after`: the first lookup, the row's tick leaving it
open (`kept`), or the first lookup's row `initial` closed in its tick and the
second lookup on the host the tick left (`moved`). -/
inductive ListenLookup (mem : memory.Memory M Bf Rn Rw Ow) (clocked after : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (eff : U64) (at_ : Usize) : Prop
  | kept (find : Tcp.find_for mem clocked net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem clocked at_ eff = ok (false, after))
  | moved {initial : Usize}
      (find : Tcp.find_for mem clocked net decoded.fields.source_port
        decoded.fields.destination_port = ok (some initial))
      (tick : Tcp.tick_row_for_take mem clocked initial eff = ok (true, after))
      (findAgain : Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))

/-- The take after the lookup and the tick, on a LISTEN row: the relation at
the host `after` the tick left and the log `l ++ events` it left, the clock
step of the take's host `start` to `clock`, the lookup that named the slot
`at_`, the LISTEN row `row` there, which takes the segment (`ListenerTakes`:
it listens on the segment's port and binding, and no row of `after` holds the
segment's connection), what the arrival reads of the datagram (as
`ListenFront` reads it), and that no reset of an ABORT is owed for the pair of a cookie it confirms. -/
structure SeatFront (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (after : Tcp M Bf Rn Rw Ow) (l events : List (CallsEv Msg)) (h : List LayerEv)
    (start clocked : Tcp M Bf Rn Rw Ow) (startNow clock : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : TcpProtoSpec.Segment) (sg : arrive.Seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) : Prop where
  rel : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h
  clock_after : after.clock = clock
  advance : Tcp.step_clock mem start startNow = ok (clock, clocked)
  lookup : ListenLookup mem clocked after net decoded clock at_
  slot : SlotSome mem after at_ row
  lis : row.state = .Listen
  takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem after row net decoded.fields.source_port
    decoded.fields.destination_port
  net_of : network_of srcA dstA = ok (some net)
  dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  seg_eq : arrive.seg_of decoded (Slice.len bytes) = ok sg
  syns_eq : syns_of dg = ok syns
  ign : syn_ignored sg.flags syns net = ok false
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
  none_owed : ∀ {ends token}, ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
    cookie.Tcp.cookie_of mem after ends sg clock = ok (some token) → NoneOwed (l ++ events) (endsToPair ends)

/-- The confirm hook, called at `mtu`, seated the connection the cookie stood
for on slot `at_` of `s` at `eff` (at the MTU `mtu` names): the
fields of `OpenCookieListenerRun.seated`. The hook
leaves `{ s with rows := back (some (cookieSynAckSent seatedRow sent)) }`. -/
inductive SeatedRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (net : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (syns : Syns) (eff : U64) (mtu : U32) : Prop
  | mk {codec : cookie.CookieCodec} {row2 listener accepted seatedRow : conn.Conn Bf Rn}
      {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {back : Option (conn.Conn Bf Rn) → Rw} {free sent : U64}
      (key : s.cookies = some codec)
      (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row2))
      (state : row2.incarnation.state = .Listen)
      (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (cookie : cookie.Tcp.cookie_of mem s ends sg eff = ok (some (peerMss, peerIsn)))
      (route : TcpEffect.deviceMss ends.network (mtu) ≠ 0#u64)
      (admitted : syn_ignored_at syns net = ok false ∧ TcpEffect.mappedOf net = false)
      (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some listener, back))
      (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
        fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff
          (mtu) = ok accepted)
      (room : conn.Conn.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieEdged accepted) = ok free)
      (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
        (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
      (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent) :
      SeatedRun mem s at_ net decoded sg syns eff mtu

/-- What a step from after the lookup and the tick gives: the general path on
`start` at `startNow` and the device MTU answers, the host it leaves is related with the arrival's
events `suffix` after `l ++ events`, the events are at the take's clock and on
time, and the host's records follow from the witness `cs` of `after`. -/
def SeatOut (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (after : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l events : List (CallsEv Msg))
    (h : List LayerEv) (start : Tcp M Bf Rn Rw Ow) (startNow clock : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) :
    Prop :=
  ∃ r final suffix,
    TcpEffect.takeGeneral mem start net bytes syns traffic startNow deviceMtu = ok (r, final) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix
      clock.val clock.val ∧
    RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) ∧
    TcpLayerTopJoin.RetiresWaits mem after final suffix

/-- **The seated step** (RFC 4987 §3.6), from after the lookup and the tick:
on a LISTEN row the lookup named, whose confirm hook seats the connection the
cookie stood for (`SeatedRun` on `after` at the take's clock and the device
MTU), on a link of a family the device carries (the arrival evidence), the
general path at the device MTU meets
`SeatOut` at every witness `cs` of `after`. -/
def CookieSeatStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {start clocked : Tcp M Bf Rn Rw Ow} {startNow clock : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)},
    SeatFront mem laws config key cookieKey deviceMtu after l events h start clocked startNow clock proto dg
      srcA dstA net bytes syns segIn decoded seg sg at_ row →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events) →
    NotBeforeInv deviceMtu mem laws after cs (l ++ events) →
    DueInv deviceMtu mem laws after cs (l ++ events) →
    SeatedRun mem after at_ net decoded sg syns clock deviceMtu →
    TcpEffect.V6Device net deviceMtu →
    SeatOut mem laws config key cookieKey deviceMtu after cs l events h start startNow clock proto dg
      net bytes syns traffic

/-- Without a key no confirmation is seated: the relation says the host has no
codec. -/
theorem cookieSeatStep_none : CookieSeatStep none deviceMtu := by
  intro M Bf Rn Rw Ow mem laws config key after l events h start clocked startNow clock proto dg
    srcA dstA net bytes syns ce segIn decoded seg sg at_ row cs F _ _ _ _ S _
  have noKey : after.cookies = none := ClockInv.cookies_none_of F.rel.clock_inv rfl
  obtain ⟨key, -⟩ := S
  rw [noKey] at key
  cases key

end TcpLayerCookieListenSplit
