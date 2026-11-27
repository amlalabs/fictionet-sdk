import TcpLayerTopHandshakeSynRecvDispatch
import TcpLayerTopDataArrivePrep

/-! # The SYN-RECEIVED continuation of the Phase 1 arrival (`TcpLayerTopHandshakeSynRecvConnected`)

`connected_synRecv_of_routes`: every decoded unicast transport segment that
`find_for` sends to a SYN-RECEIVED row meets `ArriveObl`. Its conclusion is
`TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival ... .SynReceived`,
unfolded, so this module does not import `ArrivalRoute`.

The arrival splits three ways on the selected row:

* its <SYN,ACK> is not yet sent (`SND.MAX = ISS`): the `unsent` route;
* a timer is due at the stepped clock: the `due` route;
* otherwise `TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch`, whose
  datagram and reading premises are read here from the datagram
  (`arrive_transport_setup`, the reading's own metadata) and whose `hsent` and
  `hwake` are the two cases above.

The reading's CE bit equals `ce_of`'s (`ipVersion`: the datagram's version
nibble names its network). What stays named: the two routes, and
`synRecv_dispatch`'s open premises `hco`, `hnc`,
`hproc`, `hchallenge`, `hcrossing`, stated here once per selected row or
arrival instead of once per call.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvConnected

/-- A decoded unicast transport segment selected to a SYN-RECEIVED row, with
a side condition `cond` on that row: the shape of the `unsent` and `due`
routes. -/
def SynRecvRoute {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (cond : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived → cond row →
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- The datagram's IP version nibble names the network `network_of` reads off
its addresses (`dg_addresses_spec`: the native header guard picks the address
family). -/
theorem ipVersion (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net)) :
    ((dg.packet.val.headD 0#u8).val / 16 = 6) ↔
      (match (generalizing := false) net with | .V6 _ _ => True | .V4 _ _ => False) := by
  obtain ⟨src0, dst0, net0, addr0, net0Read, _, _, family⟩ :=
    TcpLayerTopDataArrivePrep.dg_addresses_spec dg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addr0.symm.trans addresses))
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (net0Read.symm.trans network))
  rcases family with ⟨v4, a, b, -, -, rfl⟩ | ⟨v6, a, b, -, -, rfl⟩
  · exact ⟨fun six => absurd six v4, fun no => no.elim⟩
  · exact ⟨fun _ => trivial, fun _ => v6⟩

/-- The SYN-RECEIVED continuation (see the module comment). -/
theorem connected_synRecv_of_routes {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    -- The two routes split off here.
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (due : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    -- `synRecv_dispatch`'s open premises.
    (hco : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hnc : ∀ (srcA dstA : fictionet_core.addresses.Address) (segIn : TcpProtoSpec.SegmentIn)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
      (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false →
      ∀ {eff : U64} {sg : arrive.Seg} {reply : arrive.Reply} {next : conn.Conn Bf Rn},
      ¬ CrossingTimestampOutcome { row with now := eff } next sg
        (arrOf srcA dstA segIn (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival reply →
      ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival →
        y.seg.isSynAck = true →
        crossingSynAck inc.proto y = false)
    (hproc : SynRecvProcArm)
    (hchallenge : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row →
      row.state = .SynReceived → ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val)
    (hcrossing : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (srcA dstA : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (syns : Syns) (ce : Bool) (segIn : TcpProtoSpec.SegmentIn)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
      (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow}
      {back2 : Option (conn.Conn Bf Rn) → Rw} {sg : arrive.Seg} {ends : conn.Ends}
      {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
      {rs : ReceiveState} {reply : arrive.Reply} {next : conn.Conn Bf Rn},
      SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded
        (TcpLayerTopDataGeneralGoHost.takeSeg hdec) at_ row eff s0 s2 back2 sg ends →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      cs (slotRecordId at_ row) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      ∀ wr : Bool,
      (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) → Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
      ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
      SegRel sg (TcpLayerTopDataGeneralGoHost.takeSeg hdec) →
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
          ok (reply, next) →
      CrossingTimestampOutcome { row with now := eff } next sg
        (arrOf srcA dstA segIn (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival reply →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
        ok (.Done, { ({ s2 with rows := back2 (some next) } : Tcp M Bf Rn Rw Ow) with
          reports_owed := next.reports.pending || s2.reports_owed }) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    exact unsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state (Nat.le_of_not_gt sent)
  by_cases wake : row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake
  -- The reading of the datagram.
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  have synEq := TcpLayerArrive.ok_inj (synsRead.symm.trans syns)
  subst actualNet actualBytes actualSy
  -- The reading's own metadata: no return route, the source's unspecified test, the CE bit.
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (if dg.packet.val.length < 2 then false
           else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
             ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
           else
             (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceSpec : ce_of net dg = ok
      (if dg.packet.val.length < 2 then false
       else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
         ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
       else
         (((dg.packet.val.getD 1 0#u8).val % 4) == 3)) :=
    TcpLayerTopDataArrivePrep.ce_of_spec net dg (ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by
    rw [ceInput]
    exact (TcpLayerArrive.ok_inj (ceSpec.symm.trans ceRead))
  exact TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch now proto dg src dst net bytes sy ce
    input decoded slot row rel network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute prepare sent
    (hco slot row selected state)
    (hnc src dst input net bytes decoded decode slot row selected state)
    hproc
    (hchallenge slot row selected state)
    (hcrossing proto dg src dst net bytes sy ce input decoded decode slot row selected state)

#print axioms connected_synRecv_of_routes

end TcpLayerTopHandshakeSynRecvConnected
