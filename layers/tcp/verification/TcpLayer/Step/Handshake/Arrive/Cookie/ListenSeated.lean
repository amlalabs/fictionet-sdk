import TcpLayer.Step.Handshake.Arrive.Cookie.ListenKeyless
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Step
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front

/-!
# A segment to a LISTEN row at any key, from the named statements

The seated cookie step is composed (`TcpLayerCookieCompose.cookieSeatStep_of_records`)
from the proved parts and the named statements of
`Lemmas/Handshake/Cookie/Compose/Hyps.lean` (the final record's pending
obligations, the final row's records, the open's event rules). With it:

* `arrive_transport_listen_non_syn_of_hyps`: a non-SYN segment to a LISTEN row
  meets the step's obligation at any key (the split with its quiet case);
* `seatOut_of_datagram_of_hyps`: the seated step after a tick that closed the
  pair's row and a second lookup that named a listener, as the after-timeout
  sites read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerCookieCompose

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type}

/-- A non-SYN segment to a LISTEN row meets the step's obligation at any key,
from the named statements of the seated step. -/
theorem arrive_transport_listen_non_syn_of_hyps
    (records : SeatRecordsHyp) (retry : SeatRetryHyp) (npo : SeatPendingHyp)
    (valid : SeatValidHyp)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arrive_transport_listen_non_syn_of_seat (cookieSeatStep_of_records records retry npo valid) F

/-- The seated step on the listener a lookup named after the tick, from what
the step reads of the datagram, from the named statements. -/
theorem seatOut_of_datagram_of_hyps
    (records : SeatRecordsHyp) (retry : SeatRetryHyp) (npo : SeatPendingHyp)
    (valid : SeatValidHyp)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after start clocked : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {startNow clock : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (slot : SlotSome mem after at_ row) (listens : row.state = .Listen)
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem after row net decoded.fields.source_port
      decoded.fields.destination_port)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey after cs (l ++ events))
    (notBefore : NotBeforeInv mem laws after cs (l ++ events))
    (due : DueInv mem laws after cs (l ++ events))
    (seated : SeatedRun mem after at_ net decoded sg sy clock) :
    SeatOut mem laws config key cookieKey after cs l events h start startNow clock proto dg
      net bytes sy ce :=
  seatOut_of_datagram (cookieSeatStep_of_records records retry npo valid) addresses network data
    syns decode segment admitted unicast advance lookup slot listens takes clockAfter prior reads rows
    notBefore due seated

end TcpLayerCookieListenSplit
