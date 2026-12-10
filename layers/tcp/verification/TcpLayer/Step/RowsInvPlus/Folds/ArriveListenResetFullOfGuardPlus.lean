import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusFolds

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeArriveDispatch

/-! # Carried untaken and backpressure arrivals

The arrivals that leave the segment offered or untaken: the unmatched segment with a
full reset ring (dispatch), the LISTEN row and the SYN-SENT and SYN-RECEIVED rows that
owe a reset with a full ring, the unsent SYN-SENT row's quiet ACK and the zero-MSS
SYN-SENT arms. Each `_records` form is the arrival's obligation at a named witness
(`ArriveOblRecords`), from the step's `_with` form; each `_plus` form is the
obligation over the carried relation (`ArriveOblPlus`).
-/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_transport_untaken_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsSame (TcpLayerTopHandshakeArriveDispatch.arrive_transport_untaken_with now proto dg srcA dstA net bytes syns ce segIn decoded seg hRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr hreads hrows hnb hdue hans)

theorem arrive_transport_untaken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_untaken_records now proto dg srcA dstA net bytes syns ce segIn decoded seg H.toRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr hans reads rows notBefore due

end

section

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeSynRecvTake TcpLayerTopTimersTickFrame
open TcpLayerArrive (ok_inj)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeListenBackpressure

variable {M Bf Rn Rw Ow : Type}

theorem arrive_listen_reset_full_of_guard_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (reason :
      ((Flags.ofNat decoded.fields.flags.val).rst = false ∧
        (Flags.ofNat decoded.fields.flags.val).ack = true ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        syns_of dg = ok sy ∧
        (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false) ∨
      (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
        Tcp.listen_syn_would_owe_reset mem host slot sg decoded.options.mss = ok true ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly log
          (.host (.segment (tcpToAddr src) (tcpToAddr dst) input))))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey host cs log)
    (hnb : NotBeforeInv mem laws host cs log) (hdue : DueInv mem laws host cs log) :
    ArriveOblRecords mem laws config key cookieKey host cs log events now (.Upward (.Transport proto dg)) :=
  (TcpLayerTopHandshakeListenBackpressure.arrive_listen_reset_full_of_guard_with now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admitted find selected state full inputBytes below reason finish hreads hrows hnb hdue)

theorem arrive_listen_reset_full_of_guard_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (reason :
      ((Flags.ofNat decoded.fields.flags.val).rst = false ∧
        (Flags.ofNat decoded.fields.flags.val).ack = true ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        syns_of dg = ok sy ∧
        (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false) ∨
      (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
        Tcp.listen_syn_would_owe_reset mem host slot sg decoded.options.mss = ok true ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly log
          (.host (.segment (tcpToAddr src) (tcpToAddr dst) input))))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_listen_reset_full_of_guard_records now proto dg src dst net bytes sy ce input decoded slot row H.toRel prepare network decode admitted find selected state full inputBytes below reason finish reads rows notBefore due

end

#print axioms arrive_transport_untaken_records
#print axioms arrive_transport_untaken_plus
#print axioms arrive_listen_reset_full_of_guard_records
#print axioms arrive_listen_reset_full_of_guard_plus
end TcpLayerTopRowsInvPlusFolds
