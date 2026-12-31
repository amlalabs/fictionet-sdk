import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Dispatch.FreeKept
import TcpLayer.Lemmas.Handshake.Open.OwedPair

/-!
# `SeatFront` from the datagram

What a step after a tick reads of the datagram (its addresses, network, octets,
SYN handling, decoding, the segment `seg_of` made of it, and that the
datagram is unicast), with the listener the lookup named (`ListenerTakes`), gives the arrival's half of `SeatFront`: the host form's
segment and the spec segment the octets decode to. `seatFront_of_datagram`
builds `SeatFront` from it, the relation at the host the tick left, the clock
step and the lookup.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- No reset of an ABORT is owed for the pair of a cookie that the segment confirms. -/
theorem none_owed_of_lookup {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {start clocked after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {startNow clock : U64} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {ends : conn.Ends} {token}
    (free : FreeToTick mem start clock (.Upward (.Transport proto dg)))
    (queue : HostOwedMatch mem laws after log)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (named : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (confirmed : cookie.Tcp.cookie_of mem after ends sg clock = ok (some token)) :
    NoneOwed log (endsToPair ends) := by
  refine TcpLayerTopHandshakeOpen.none_owed queue fun _ _ slot owes => ?_
  obtain ⟨_, _, addresses', network', -⟩ := TcpEffect.typed_network dg
  cases Library.ok_inj (addresses.symm.trans addresses')
  cases Library.ok_inj (network.symm.trans network')
  obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem advance
  have free : FreeToTick mem { start with clock := TcpLayerStepClock.effNow start startNow } _ _ :=
    free.of_same_rows ⟨rfl, fun _ => rfl⟩
  have gone {i closed} (find : Tcp.find_for mem _ _ _ _ = ok (some i))
      (tick : Tcp.tick_row_for_take mem _ i clock = ok (closed, after)) :=
    free.gone_after laws tick (.inr ⟨_, _, _, _, _, data, decode, segment, named, find,
      cookie_of_ticked tick ▸ confirmed⟩) slot owes
  cases lookup with
  | kept find tick => exact gone find tick
  | moved find tick => exact gone find tick

/-- `SeatFront` from what a step after the tick reads of the datagram. -/
theorem seatFront_of_datagram {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {after start clocked : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {startNow clock : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (slot : SlotSome mem after at_ row) (listens : row.state = .Listen)
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem after row net decoded.fields.source_port
      decoded.fields.destination_port)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (free : FreeToTick mem start clock (.Upward (.Transport proto dg)) := by assumption) :
    ∃ segIn seg, SeatFront mem laws config key cookieKey deviceMtu after l events h start clocked startNow
      clock proto dg src dst net bytes sy segIn decoded seg sg at_ row := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  exact ⟨input, wireSegment, prior, clockAfter, advance, lookup, slot, listens, takes, network, decode,
    segment, syns, admitted, receivedWire, header, inputBytes, inputLocal, broadcast.trans unicast,
    broadcast, sourceValid, pairNet, below,
    none_owed_of_lookup free prior.host_queue.owed_match addresses network data decode segment advance lookup⟩

/-- The seated step on the listener a lookup named after the tick, from what
the step reads of the datagram (`seatFront_of_datagram`). -/
theorem seatOut_of_datagram {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} (seat : CookieSeatStep cookieKey deviceMtu)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {after start clocked : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {startNow clock : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {traffic : U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (slot : SlotSome mem after at_ row) (listens : row.state = .Listen)
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem after row net decoded.fields.source_port
      decoded.fields.destination_port)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events))
    (seated : SeatedRun mem after at_ net decoded sg sy clock deviceMtu)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem start clock (.Upward (.Transport proto dg)) := by assumption) :
    SeatOut mem laws config key cookieKey deviceMtu after cs l events h start startNow clock proto dg
      net bytes sy traffic := by
  obtain ⟨segIn, seg, front⟩ := seatFront_of_datagram addresses network data syns decode segment
    admitted unicast advance lookup slot listens takes clockAfter prior
  exact seat front reads rows notBefore due seated v6ev

end TcpLayerCookieListenSplit
