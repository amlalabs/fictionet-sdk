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
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopHandshakeArriveListenSyn: the decoded LISTEN + SYN arrival with the records -/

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
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- Read back the selected listener's accepted records from a decoded datagram. -/
theorem arrive_transport_listen_syn_decoded_with_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {at_ : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (readSyns : syns_of dg = ok syns)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (selected : SlotSome mem s at_ row)
    (listen : row.state = .Listen)
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (usableMss : ListenSynMssUsable row decoded)
    {cs : Nat → List (Inc Msg)}
    (pre : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l) :
    ListenSynAcceptResult mem laws config key s cs l h now (.Upward (.Transport proto dg)) at_ row decoded := by
  obtain ⟨src', dst', net', bytes', syns', ce, input,
    actualAddresses, actualNetwork, actualDatagram, actualSyns, -, inputBytes, inputLocal,
    broadcast, sourceValid, -, read, _, finish⟩ := arrive_transport_setup mem proto dg h
  have pair : (src', dst') = (src, dst) := ok_inj (actualAddresses.symm.trans addresses)
  obtain ⟨sourceEq, destEq⟩ := Prod.mk.inj pair
  subst src'
  subst dst'
  have netEq : net' = net := Option.some.inj (ok_inj (actualNetwork.symm.trans network))
  have bytesEq : bytes' = bytes := ok_inj (actualDatagram.symm.trans datagram)
  have synsEq : syns' = syns := ok_inj (actualSyns.symm.trans readSyns)
  subst net'
  subst bytes'
  subst syns'
  obtain ⟨seg, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by
    rw [header]
  have synFlag : seg.header.flags.syn = true := by rw [flags]; exact syn
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice seg.mssValues (decoded.options.mss.map (·.val)) := by
    rw [options.mss]
    exact choice seg.mssValues
  have scaleChoice : OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    rw [options.ws]
    exact choice seg.wsValues
  have timestampChoice : OptionChoice seg.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice seg.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [options.ts]
    exact choice seg.tsValues
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) => item.ip.ipOptions = [] ∧ item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← read]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ipOptions, returnRoute, sourceMatch⟩ := inputMetadata
  obtain ⟨syns'', actualSyns, validate⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have sameSyns : syns'' = syns := ok_inj (actualSyns.symm.trans readSyns)
  subst syns''
  rw [admitSyn] at validate
  have admitted : discardsSyn
      ({ segment := seg
         broadcastDestination :=
           dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
             (netSwap (netOf net)).localGroup
         sourceValid := !dg.source_directed_broadcast && !dg.source_anycast &&
           !(netSwap (netOf net)).remoteGroup
         sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
    cases net <;> exact (ok_inj validate).symm
  have inputAdmitted : discardsSyn
      ({ segment := seg
         broadcastDestination := input.facts.broadcastDestination
         sourceValid := input.facts.sourceValid
         more := input.facts.more
         ce := input.facts.ce
         returnRoute := input.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
    change (seg.header.flags.syn &&
      (input.facts.broadcastDestination || !input.facts.sourceValid ||
        unspecifiedSource (tcpToAddr src))) = false
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    exact admitted
  have localUnicast : (netSwap (netOf net)).localGroup = false :=
    (Bool.or_eq_false_iff.mp unicast).2
  exact arrive_transport_listen_syn_with_records now proto dg src dst net bytes syns ce input decoded seg at_ row
    rel network decode admitSyn find selected listen
    (by rw [flags]; exact rst) (by rw [flags]; exact ack) synFlag (by rw [flags]; exact fin) receivedWire header
    mssChoice scaleChoice timestampChoice options.sp inputBytes inputLocal ipOptions sourceMatch
    returnRoute
    inputAdmitted (broadcast.trans unicast) localUnicast read usableMss
    (fun r s' => finish s s' now r (broadcast.trans unicast)) pre

end TcpLayerTopHandshakeArriveListenSyn
