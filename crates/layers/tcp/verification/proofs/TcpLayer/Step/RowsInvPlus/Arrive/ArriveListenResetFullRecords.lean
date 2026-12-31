import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## The path probe notice -/

theorem arrive_probe_due_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.ProbeDue p pn) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeRowSpecs.arrive_probe_due_with now p pn hRel hreads hrows hnb hdue)

theorem arrive_probe_due_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.ProbeDue p pn) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_probe_due_records now p pn H.toRel reads rows notBefore due

theorem arrive_probe_due_waits {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.ProbeDue p pn) :=
  TcpLayerTopJoin.arrive_with_waits_of_rows_same H fun _ reads rows notBefore due =>
    TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ ⟨related, same, rest⟩ => ⟨related, by rw [same],
      fun _ => by rw [same], rest⟩)
      (TcpLayerTopHandshakeRowSpecs.arrive_probe_due_with now p pn H.toRel reads rows notBefore due)

/-- Closed-port untaken arrival (`s.owed_len = cap`) at a named witness `cs`. -/
theorem arrive_closed_port_untaken_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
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
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes deviceMtu)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsSame
    (arrive_transport_untaken_with now proto dg srcA dstA net bytes syns traffic segIn decoded seg
      hRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
      hreads hrows hnb hdue hans)

theorem arrive_listen_reset_full_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (synsRead : syns_of dg = ok syns)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ kept => kept.1)
    (arrive_listen_reset_full_with (v6ev := fun _ => v6ev) now proto dg srcA dstA net bytes syns traffic segIn decoded
    at_ row hRel hprep hnet_of hdec hign hfind hslot hlis hfull hrst hack addresses data synsRead
    unicast hbytes_eq hbelow_eq htake_arr hreads hrows hnb hdue)

end

#print axioms arrive_probe_due_records
#print axioms arrive_probe_due_plus
#print axioms arrive_closed_port_untaken_records
#print axioms arrive_listen_reset_full_records
end TcpLayerTopRowsInvPlusArrive
