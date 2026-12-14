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
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Compose.UnsentQuietAck
import TcpLayer.Lemmas.Handshake.SynSent.Compose.ZeroMssTaken
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Handshake.SynSent.Process.SynSentRemainderOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusFolds

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeSynSentFolded

variable {M Bf Rn Rw Ow : Type}

theorem arrive_synSent_full_reset_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump (TcpLayerTopHandshakeSynSentFolded.arrive_synSent_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state guard hreads hrows hnb hdue)

theorem arrive_synSent_full_reset_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (guard : QuietSynSentFullReset laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      row decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded)) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_synSent_full_reset_records H.toRel prepare addresses network datagram decode unicast syns admitted find selected state guard reads rows notBefore due

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerArrive (ok_inj)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeSynRecvArmOtherUntaken

variable {M Bf Rn Rw Ow : Type}

theorem synRecv_arm_untaken_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwould : Tcp.row_would_owe_reset mem s2 at_ sg = ok true)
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
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump (TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken_with F hRel hslot hsr hprep hfull hwould hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr hreads hrows hnb hdue)

theorem synRecv_arm_untaken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwould : Tcp.row_would_owe_reset mem s2 at_ sg = ok true)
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
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    synRecv_arm_untaken_records F H.toRel hslot hsr hprep hfull hwould hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr reads rows notBefore due

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentZeroMss
open TcpLayerTopHandshakeSynSentCrossingArrive
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerArrive (ok_inj)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeSynSentCompose

variable {M Bf Rn Rw Ow : Type}

theorem synSent_unsent_quiet_ack_arriveObl_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (owe : (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump (TcpLayerTopHandshakeSynSentCompose.synSent_unsent_quiet_ack_arriveObl_with rel owe full addresses network datagram decode unicast syns admitted find selected state unsent quiet noRst ackSet hreads hrows hnb hdue)

theorem synSent_unsent_quiet_ack_arriveObl_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (owe : (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (noRst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false)
    (ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    synSent_unsent_quiet_ack_arriveObl_records H.toRel owe full addresses network datagram decode unicast syns admitted find selected state unsent quiet noRst ackSet reads rows notBefore due

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentZeroMss
open TcpLayerTopHandshakeSynSentCrossingArrive
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerArrive (ok_inj)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeSynSentCompose

variable {M Bf Rn Rw Ow : Type}

theorem arrive_synSent_zeroMss_full_reset_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump (TcpLayerTopHandshakeSynSentCompose.arrive_synSent_zeroMss_full_reset_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet proc zero full hreads hrows hnb hdue)

theorem arrive_synSent_zeroMss_full_reset_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (proc : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_synSent_zeroMss_full_reset_records H.toRel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet proc zero full reads rows notBefore due

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopHandshakeSynSentCrossingArrive (SynSentCrossingGuard CrossingRowOk
  arrive_synSent_crossing)
open TcpLayerTopHandshakeSynSentZeroMss (SynSentZeroBareGuard arrive_synSent_zeroMss_bare)
open TcpLayerTopHandshakeSynSentZeroMssAbort (SynSentZeroSynAckGuard arrive_synSent_zeroMss_synAck)
open TcpLayerTopHandshakeSynSentEstArrive (SynSentSynAckBareGuard SynSentFactsOk SynAckReactOk
  arrive_synSent_synAck_bare)
open TcpLayerTopHandshakeSynSentEstText (Textual)
open TcpLayerTopHandshakeSynSentDue (SynSentDueInputs TakenArriveObl arrive_synSent_due
  synSent_sent_controlOnly)
open TcpLayerStepClock (effNow)
open TcpLayerArrive (ok_inj)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive
open TcpLayerTopHandshakeSynSentProcess

variable {M Bf Rn Rw Ow : Type}

theorem arrive_synSent_zeroMss_full_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowBump (TcpLayerTopHandshakeSynSentProcess.arrive_synSent_zeroMss_full_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet process zero full hreads hrows hnb hdue)

theorem arrive_synSent_zeroMss_full_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded))
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_synSent_zeroMss_full_records H.toRel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet process zero full reads rows notBefore due

end

#print axioms arrive_synSent_full_reset_records
#print axioms arrive_synSent_full_reset_plus
#print axioms synRecv_arm_untaken_records
#print axioms synRecv_arm_untaken_plus
#print axioms synSent_unsent_quiet_ack_arriveObl_records
#print axioms synSent_unsent_quiet_ack_arriveObl_plus
#print axioms arrive_synSent_zeroMss_full_reset_records
#print axioms arrive_synSent_zeroMss_full_reset_plus
#print axioms arrive_synSent_zeroMss_full_records
#print axioms arrive_synSent_zeroMss_full_plus

end TcpLayerTopRowsInvPlusFolds
