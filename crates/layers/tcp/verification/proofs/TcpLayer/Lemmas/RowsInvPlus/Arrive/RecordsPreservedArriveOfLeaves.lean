import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import Pool
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Decoded
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenSynAcceptPlusOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Listen.IgnoredRoute
import TcpLayer.Lemmas.Handshake.Listen.SynByte
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveTransportNoRowPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.TransportIgnoredPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenerZeroMssPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenNonSynPlus
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt

/-! # `RecordsPreserved.arrive` from the active leaves

`arrive_listen_syn_usable_plus` takes a usable `LISTEN` `<SYN>`;
`arrive_transport_decoded_over` and `arrive_transport_of_decoded_plus` dispatch a transport
arrival across the non-active arms; `recordsPreserved_arrive_of_leaves` routes every
arrival and leaves only the active connection and ICMP leaves as parameters. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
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
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Taken-branch `listenSynUsable` leaf over `TcpTopInvPlus`:
a unicast, admitted, pure-SYN segment with usable MSS matching a `LISTEN` row is accepted
and preserves `TcpTopInvPlus`. -/
def ListenSynAcceptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    (Flags.ofNat decoded.fields.flags.val).fin = false →
    ListenSynMssUsable deviceMtu net row decoded →
    TcpEffect.V6Device net deviceMtu →
    ∃ s' es,
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s') ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      TcpLayerTopJoin.RetiresWaits mem s s' es ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)

/-- Turn the selected native listener acceptance into a carried arrival. -/
theorem listenSynAcceptPlus :
    ListenSynAcceptPlus mem laws config key cookieKey deviceMtu := by
  intro s l h now proto dg src dst net bytes decoded sy slot row H addresses network datagram
    decode unicast syns admission find selected listens rst ack syn fin usable v6ev
  obtain ⟨cs, reads, rows, nb, due⟩ := H.witness
  by_cases hmap : TcpEffect.mappedOf net = true
  · obtain ⟨ce, -, ceRead, -⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_read mem proto dg h addresses network datagram syns
    obtain ⟨final, suffix, taken, rel, atTime, onTime, recStep, stable⟩ :=
      TcpLayerListenMappedAfterTimeout.listener_mapped_run_direct (ce := ce) now proto dg addresses network
        datagram syns decode admission unicast find selected listens rst ack syn fin hmap (.inr usable)
        H.toRel reads rows.1 nb due
    have arrived := TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem s final now proto dg
      addresses network datagram syns ceRead taken unicast
    exact ⟨final, suffix, arrived,
      TcpTopInvPlus.of_step rel recStep rows.2, TcpLayerTopJoin.RetiresWaits.of_stable stable, atTime, onTime⟩
  · have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
    obtain ⟨after, arrived, ⟨events, rel, atTime, onTime, step⟩, stable⟩ :=
      arrive_transport_listen_syn_decoded_with_records (v6ev := v6ev) now proto dg H.toRel addresses network datagram
        syns decode unmapped admission find selected listens unicast rst ack syn fin usable
        (cs := cs) ⟨reads, rows.1, nb, due⟩
    exact ⟨after, events, arrived,
      TcpTopInvPlus.of_step rel step rows.2, TcpLayerTopJoin.RetiresWaits.of_stable stable, atTime, onTime⟩

/-- The `LISTEN` usable-SYN arrival over the carried relation: the accepted
child's records step, as the arrival obligation. -/
theorem arrive_listen_syn_usable_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (listens : row.state = .Listen)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (usable : ListenSynMssUsable deviceMtu net row decoded)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨after, events, arrived, plus, stable, atTime, onTime⟩ :=
    listenSynAcceptPlus now proto dg src dst net bytes decoded sy slot row H addresses network
      datagram decode unicast syns admission find selected listens rst ack syn fin usable v6ev
  exact ⟨after, events, arrived, ⟨plus, by simpa using stable⟩, atTime, onTime⟩

/-- A decoded unicast segment whose SYN the host ignores is taken. -/
theorem arrive_transport_ignored_decoded_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) {sy : Syns}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (synsRead : syns_of dg = ok sy) (ignored : syn_ignored decoded.fields.flags sy net = ok true) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu host log events now
      (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead, dataRead,
    actualSyns, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  obtain rfl := ok_inj (synsRead.symm.trans actualSyns)
  have finishUnicast : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    fun r next ht => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem host next now proto dg
      addresses network datagram synsRead ceRead (by rw [rel.clock_inv.device_mtu_eq] at *; exact ht) unicast
  obtain ⟨seg, received, header, -⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  -- An ignored SYN reads no device MTU: its `take_with_ce` run is the run at `device_mtu`.
  have synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true := by
    cases bit : ((decoded.fields.flags &&& arrive.SYN) != 0#u8)
    · rw [TcpEffect.syn_ignored_eq, TcpLayerHas.has_eq, bit] at ignored
      simp at ignored
    · rfl
  have synWire : seg.header.flags.syn = true := by
    have test := TcpLayerArrive.has_syn decoded.fields.flags
    rw [TcpLayerHas.has_eq] at test
    rw [flags, ← Result.ok_injective test]
    exact synSet
  obtain ⟨_, b, octet, synOctet⟩ := TcpLayerListenMtu.syn_byte_of_received receivedWire synWire
  exact arrive_transport_ignored_plus now proto dg src dst net bytes sy ce input decoded seg H
    hostTime decode synsRead ignored receivedWire header inputBytes inputLocal broadcast sourceValid
    pairNet below (fun r s' ht => finishUnicast r s'
      (TcpLayerListenMtu.take_with_mtu_of_take_with_ce_ignored mem host.device_mtu octet synOctet decode
        ignored (by cases ce <;> simpa [TcpLayerTakeWithCe.take_with_ce_eq] using ht)))

/-- Dispatch a decoded unicast transport arrival across all non-active arms (`syn_ignored = true`,
`.closedPort` with room or full queue, `.listen` non-SYN with room or full queue, `.listen`
rejected zero-MSS SYN with room or full queue) and hand the active connection arms
(`listen` usable-MSS SYN accept, `synSent`, `synReceived`, `openData`, `closing`) to their leaves. -/
theorem arrive_transport_decoded_over
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {Related : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (prepare : 0 < host.owed_len.val → OwesReply mem host now)
    (listenerTimestamp : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem host slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu host cs log →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (listenSynUsable : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      (Flags.ofNat decoded.fields.flags.val).fin = false →
      ListenSynMssUsable deviceMtu net row decoded →
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)))
    (synSent : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynSent →
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)))
    (synReceived : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynReceived →
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)))
    (openData : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsOpenDataState row.state →
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)))
    (closing : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsClosingState row.state →
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)))
    (carry : ∀ next after crossed, TcpTopInvPlus mem laws config key cookieKey deviceMtu next after crossed ∧
      TcpLayerTopJoin.RetiresWaits mem host next (after.drop log.length) → Related next after crossed)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem host now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu) :
    ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)) := by
  have carryWaits
      (receipt : TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu host log events now
        (.Upward (.Transport proto dg))) :
      ArriveOblOver mem config key cookieKey deviceMtu Related host log events now (.Upward (.Transport proto dg)) :=
    ArriveOblOver.mono carry receipt
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, sy, ce, input, addrRead, netRead, dataRead,
    synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have finishUnicast : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    fun r next ht => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem host next now proto dg
      addresses network datagram synsRead ceRead (by rw [rel.clock_inv.device_mtu_eq] at *; exact ht) unicast
  obtain ⟨seg, received, header, optionsRep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨actualSy, actualSyns, synCheck⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have synEq := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  obtain ⟨ignore, ignored⟩ : ∃ ignore : Bool,
      syn_ignored decoded.fields.flags sy net = ok ignore := ⟨_, synCheck⟩
  cases ignore
  · obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
    have target := arrive_transport_target net decoded.fields.source_port decoded.fields.destination_port rows
    have cap := rel.clock_inv.owed_len_le
    cases target with
    | closedPort find =>
      refine carryWaits ?_
      exact arrive_transport_no_row_waits now proto dg src dst net bytes sy ce input decoded seg H prepare
        network decode synsRead ignored find receivedWire header optionsRep inputBytes inputLocal
        (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
    | listen slot row find selected state =>
      let f := Flags.ofNat decoded.fields.flags.val
      by_cases pure : f.rst = false ∧ f.ack = false ∧ f.syn = true ∧ f.fin = false
      · by_cases usable : ListenSynMssUsable deviceMtu net row decoded
        · exact listenSynUsable sy slot row synsRead ignored find selected state pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 usable
        · by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
          · have port := (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).1
            refine carryWaits ?_
            exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ kept => ⟨kept.1, kept.2⟩)
              (arrive_transport_listener_zero_mss_plus now proto dg src dst net bytes sy ce input decoded slot row H
              network decode ignored find selected state port room usable synsRead inputBytes
              (broadcast.trans unicast) broadcast sourceValid
              (fun _ incoming reads0 rows0 => (selected_listener_dispatch_arrive src dst net _ _ slot row
                network find selected state reads0 rows0).2 incoming)
              (listenerTimestamp slot row selected state) pure.1 pure.2.1 pure.2.2.1 pure.2.2.2
              inputLocal pairNet below finishUnicast)
          · have full := Nat.le_antisymm cap (Nat.le_of_not_gt room)
            exact carryWaits (arrive_listener_zero_mss_full_plus (v6ev := v6ev) now proto dg src dst net bytes decoded sy ce
              input slot row H prepare network decode synsRead ignored find selected state full usable
              pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 (listenerTimestamp slot row selected state)
              inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast)
      · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
            seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
          rw [flags]
          change f.rst = true ∨ f.ack = true ∨ f.syn = false ∨ f.fin = true
          by_cases rst : f.rst = true
          · exact Or.inl rst
          · by_cases ack : f.ack = true
            · exact Or.inr (Or.inl ack)
            · by_cases syn : f.syn = true
              · exact Or.inr (Or.inr (Or.inr (Bool.eq_true_of_not_eq_false fun fin =>
                  pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn, fin⟩)))
              · exact Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr syn)))
        by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
        · exact carryWaits (arrive_transport_listen_non_syn_plus (v6ev := v6ev) now proto dg src dst net bytes sy ce input decoded seg
            slot row H network decode synsRead ignored find selected state nonSyn
            (fun _ => room) receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
            below finishUnicast)
        · by_cases reset : f.rst = false ∧ f.ack = true
          · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
            exact carryWaits (arrive_listen_reset_full_plus (v6ev := v6ev) now proto dg
              src dst net bytes sy ce input decoded slot row H prepare network decode ignored find
              selected state full reset.1 reset.2 addresses datagram synsRead unicast inputBytes below
              finishUnicast)
          · refine carryWaits (arrive_transport_listen_non_syn_plus (v6ev := v6ev) now proto dg src dst net bytes sy ce input decoded seg
              slot row H network decode synsRead ignored find selected state nonSyn
              ?_ receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
              below finishUnicast)
            rw [flags]
            exact fun flagsReset => False.elim (reset flagsReset)
    | synSent slot row find selected state =>
      exact synSent sy slot row synsRead ignored find selected state
    | synReceived slot row find selected state =>
      exact synReceived sy slot row synsRead ignored find selected state
    | openData slot row find selected state =>
      exact openData sy slot row synsRead ignored find selected state
    | closing slot row find selected state =>
      exact closing sy slot row synsRead ignored find selected state
  · exact carryWaits (arrive_transport_ignored_decoded_plus now proto dg src dst net bytes decoded H
      addresses network datagram decode unicast synsRead ignored).over

/-- Dispatch any `.Upward (.Transport proto dg)` arrival over `TcpTopInvPlus` into:
- group decoded arrival (discharged via `arrive_transport_group_plus`),
- group decode-error arrival (discharged via `arrive_transport_discarded_same_plus`),
- unicast decode-error arrival (`discardedUnicast`),
- unicast decoded arrival (dispatched through `arrive_transport_decoded_over`). -/
theorem arrive_transport_of_decoded_plus {Goal : Prop}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (discardedUnicast : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      (∀ event ∈ toHostLog log, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, s') →
        Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      Goal)
    (decoded : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (d : fictionet_proto_tcp.segment.Decoded),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      Goal)
    (taken : TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu host log events now
      (.Upward (.Transport proto dg)) → Goal) :
    Goal := by
  have rel := H.toRel
  obtain ⟨src, dst, net, bytes, sy, ce, input, addresses, network, datagram,
    synsRead, ceRead, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨read, decode, decodedWire⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have clocked {eff : U64}
      (arrived : Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) =
        ok (.Done, { host with clock := eff }))
      (receipt : TakenOver mem config key cookieKey deviceMtu
        (TcpTopInvPlus mem laws config key cookieKey deviceMtu) host log events now
        (.Upward (.Transport proto dg))) : Goal := by
    obtain ⟨after, suffix, run, kept, atTime, onTime⟩ := receipt
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (run.symm.trans arrived))
    exact taken ⟨_, suffix, arrived,
      ⟨kept, TcpLayerTopJoin.RetiresWaits.of_stable (.of_rows (fun _ _ => rfl) rfl)⟩, atTime, onTime⟩
  cases read with
  | Ok d =>
    cases group : input.facts.broadcastDestination with
    | false =>
      exact decoded src dst net bytes d addresses network datagram decode (broadcast.symm.trans group)
    | true =>
      obtain ⟨seg, received, _, _⟩ := decodedWire
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact received
      exact clocked (clockOnly host now eff group clock) (arrive_transport_group_plus now eff proto dg src dst net bytes input seg H effVal
        hostTime (clockOnly host now eff group clock) group inputBytes inputLocal pairNet below wire)
  | Err e =>
    have reason : TcpSegmentRfc.errOf e = decodeErrorOf e := by cases e <;> rfl
    have wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf e)) := by
      rw [← reason]
      have checked := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Err e) decode
      cases net <;> exact checked
    cases group : input.facts.broadcastDestination with
    | false =>
      exact discardedUnicast src dst net bytes sy ce input e hostTime decode inputBytes inputLocal
        pairNet below wire (fun r s' ht => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem
          host s' now proto dg addresses network datagram synsRead ceRead ht (broadcast.symm.trans group))
    | true =>
      exact clocked (clockOnly host now eff group clock) (arrive_transport_discarded_same_plus now eff proto dg src dst net bytes input e H effVal
        hostTime (clockOnly host now eff group clock) inputBytes inputLocal pairNet below wire)

/-- Drop-in `recordsPreserved_arrive_of_leaves` matching the exact signature of
`RecordsPreserved.arrive` (`TcpLayer/Top/Assembly/Discharges/`), routing every
arrival input `b : Bl` across all non-active arms and leaving only the active connection/ICMP
leaves parameterized. -/
theorem recordsPreserved_arrive_of_leaves
    (prepare : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      0 < s.owed_len.val → OwesReply mem s now)
    (listenerTimestamp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row))
    (icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Error p e)))
    (discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, s') →
        Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      (Flags.ofNat decoded.fields.flags.val).fin = false →
      ListenSynMssUsable deviceMtu net row decoded →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsOpenDataState row.state →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsClosingState row.state →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      (∀ p pn, b ≠ .ProbeDue p pn) →
      (∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv},
        TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' →
        s'.rows = s.rows →
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey deviceMtu s' cs' l' ∧
          NotBeforeInv deviceMtu mem laws s' cs' l' ∧
          DueInv deviceMtu mem laws s' cs' l' ∧
          RecordsInv deviceMtu laws s' cs') →
      TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  intro s l h now b H hnotProbe _ v6ev
  cases b with
  | ProbeDue p pn => exact False.elim (hnotProbe p pn rfl)
  | Upward up =>
    cases up with
    | Error p e => exact icmp now p e H
    | Transport proto dg =>
      refine arrive_transport_of_decoded_plus now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          discardedUnicast now proto dg src dst net bytes sy ce input decErr H)
        (fun src dst net bytes d addresses network datagram decode unicast => ?_) (fun taken => taken.over.toPlus)
      have v6ev : TcpEffect.V6Device net deviceMtu :=
        TcpEffect.v6Device_of_arrival v6ev addresses network
      exact arrive_transport_decoded_over (carry := fun _ _ _ kept => kept.1) (v6ev := fun _ => v6ev) now proto dg src dst net bytes d H
        addresses network datagram decode unicast
        (prepare now H) (listenerTimestamp H)
        (listenSynUsable now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synSent now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synReceived now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (openData now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (closing now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)

end

#print axioms listenSynAcceptPlus
#print axioms arrive_listen_syn_usable_plus
#print axioms arrive_transport_decoded_over
#print axioms arrive_transport_of_decoded_plus
#print axioms recordsPreserved_arrive_of_leaves

end TcpLayerTopRowsInvPlusArrive
