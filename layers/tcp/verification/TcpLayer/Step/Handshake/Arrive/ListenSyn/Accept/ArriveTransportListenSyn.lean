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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

theorem ListenSynAcceptResult.arriveObl
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (accepted : ListenSynAcceptResult mem laws config key cookieKey s cs l h now b at_ row decoded) :
    ArriveObl mem laws config key cookieKey s l h now b := by
  obtain ⟨s', es, _, arrived, rel, atTime, onTime, _, _⟩ := accepted
  refine ⟨.Done, s', arrived, trivial, Or.inl ⟨es, rel, atTime, onTime, ?_, ?_⟩⟩
  · intro impossible
    cases impossible
  · intro _ impossible
    cases impossible

theorem arrive_transport_listen_syn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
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
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (arrive_transport_listen_syn_with_records now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row hRel hnet_of hdec hign hfind hslot hlis hrst hack hsyn hfin hrec_raw
    hseg_hdr hmss_oc hws_oc hts_oc hsp_oc hsegIn_bytes hsegIn_loc hsegIn_opts hsourceMatch
    hsegIn_ret hdisc_false hnotGroup hloc_grp_false hbelow_eq usableMss htake_arr
    (cs := cs) ⟨reads, rows, notBefore, due⟩).arriveObl

end TcpLayerTopHandshakeArriveListenSyn
