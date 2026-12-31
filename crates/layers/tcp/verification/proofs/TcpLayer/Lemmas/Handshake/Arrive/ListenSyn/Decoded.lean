import TcpLayer.Lemmas.Handshake.Specs.FreeOfSyn
import TcpLayer.Top.Join.RowsKept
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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- Read back the selected listener's accepted records from a decoded datagram. -/
theorem arrive_transport_listen_syn_decoded_with_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {at_ : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (readSyns : syns_of dg = ok syns)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unmapped : TcpEffect.mappedOf net = false)
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (selected : SlotSome mem s at_ row)
    (listen : row.state = .Listen)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (usableMss : ListenSynMssUsable deviceMtu net row decoded)
    (free : FreeToAnswer mem s (.Upward (.Transport proto dg)))
    {cs : Nat → List (Inc Msg)}
    (pre : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s cs l ∧ NotBeforeInv deviceMtu mem laws s cs l ∧ DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ∃ s', Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s') ∧
      ListenSynAcceptResult mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) s' ∧
      TcpLayerTopJoin.RowsRel mem (fun _ old next => next.incarnation.wait_v6 = old.incarnation.wait_v6) s s' := by
  obtain ⟨traffic, input, ceRead, inputBytes, inputLocal, -, returnRoute, sourceMatch,
    broadcast, sourceValid, read, -⟩ := arrive_transport_read mem proto dg h addresses network datagram readSyns
  obtain ⟨seg, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by
    rw [header]
  have synFlag : seg.header.flags.syn = true := by rw [flags]; exact syn
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have timestampChoice : OptionChoice seg.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice seg.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [options.ts]
    exact choice seg.tsValues
  have inputAdmitted := arrive_transport_syn_admitted dg network readSyns admitSyn flags broadcast sourceValid
  have localUnicast : (netSwap (netOf net)).localGroup = false :=
    (Bool.or_eq_false_iff.mp unicast).2
  exact arrive_transport_listen_syn_with_records (v6ev := v6ev) now proto dg src dst net unmapped bytes syns traffic
      input decoded seg at_ row
    rel network decode admitSyn find selected listen
    (by rw [flags]; exact rst) (by rw [flags]; exact ack) synFlag (by rw [flags]; exact fin) receivedWire header
    options.mss options.ws timestampChoice options.sp inputBytes inputLocal sourceMatch returnRoute
    (free.syn_apart rel.host_queue.owed_match addresses network datagram decode flags (by rwa [flags]) (by rwa [flags]) synFlag)
    inputAdmitted (broadcast.trans unicast) localUnicast read usableMss
    (fun r s' taken => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s s' now proto dg addresses network datagram readSyns
        ceRead rfl taken unicast) pre

end TcpLayerTopHandshakeArriveListenSyn
