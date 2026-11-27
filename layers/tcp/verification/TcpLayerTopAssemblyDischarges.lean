import TcpLayerTopPhases
import TcpLayerTopHandshakeOpen
import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopHandshakeSynRecvConnected
import TcpLayerTopHandshakeSynRecvProcGo
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopDataPhaseSelect
import TcpLayerTopDataArrivePrep
import TcpLayerTopCloseArrivalInputs
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopCloseTwStay
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersFinished
import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersTickRtoOk

/-! # Landable `tcp_meets_rfc` Discharges & Live Composition (`rel/main-candidate` `478319df08`)

Standalone, zero-`sorry` donor module compiling cleanly against `rel/main-candidate`
(`478319df08`) without importing the two remaining external pre-existing red modules
(`TcpLayerTopHandshakeArriveIcmpEnd` via `TcpLayerTopHandshakeArrivalRoute`, and
`TcpLayerTopDataPhase`).

## Concrete discharges & compositions included here
* **Phase 1 (`listenerTimestamp_of_rowMatchesInc`, `connected_synSent_live`, `connected_synRecv_live`,
  `call_open_active_impl`, `call_open_passive_impl`):**
  - `listenerTimestamp` (`TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback`)
    discharged unconditionally from `RowMatchesInc.settings_reads.1`
    (`tsOfferSetting` = `(Settings.read {} ...).timestamps`), matching
    `TcpLayerTopHandshakeArrivalRoute.arrive_handshake_of_continuations` (`3147949c4f`).
  - `dg_ipVersion_of_addresses` from `TcpLayerTopDataArrivePrep.dg_addresses_spec`
    (matching `TcpLayerTopHandshakeSynRecvConnected.ipVersion` on `rel/main-candidate`).
  - `connected_synSent_of_remainder` wired with `owes_prepare_of_owed_pos_of_prepare_total`,
    leaving `synSentUnsent`, `synSentDue`, `synSentProcess`.
  - `connected_synRecv_of_routes` wired with `owes_prepare_of_owed_pos_of_prepare_total`,
    `synRecvProcArm_of_go (synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn)`,
    and `RowMatchesInc.settings_reads.2` (leaving `challengeCountOk` for challenge limits).
* **Phase 2 (`dataArrive_live`):**
  - `TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast` +
    `TcpLayerTopPhases.phase_two_data` (`DataSend`, `DataRecv`, `DataTakeFast` plugged;
    open-row arrival split into `dataDue`, `dataQuietEst`, `dataQuietOther`).
* **Phase 3 (`closeGoStep_of_inputs_live`, `closeInputs_live`):**
  - `TcpLayerTopCloseArrivalInputs.close_inputs` (`prepare_owed`, `time_wait_due`),
    `TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener` (discharged via
    `RowMatchesInc.settings_reads.1`), `RowMatchesInc.tw_retransmit_clear`,
    `RowMatchesInc.settings_reads.1` (`time_wait_timestamp`),
    `RowMatchesInc.settings_reads.2` (reducing challenge checks to `challengeCountOk`),
    `TcpLayerTopCloseTwStay.time_wait_stay` (reducing `time_wait_stay` to `TwRowFacts`),
    `TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs` (`CloseGoInputs → CloseGoStep`),
    `TcpLayerTopCloseArriveClosingArms.close_arrival_quiet` (quiet `Closing`/`LastAck` via `478319df08`),
    and `TcpLayerTopCloseArrivePeerFin.peerFin_arrival` + `peerFinGoStep_of_inputs`
    (quiet open-data `<FIN>` via `ce8b747168`).
* **Phase 4 (`prepareStep_live`):**
  - `TcpLayerTopTimersProgressWrap.prepare_owed_reset_step` (immediate owed-reset queue: 100% closed),
    `TcpLayerTopTimersProgressWrap.prepare_records_of_offers`,
    `TcpLayerTopTimersFinished.prepare_none_continuations` (`o = none`: 100% closed),
    `TcpLayerTopTimersProgress.offer_of_not_due` + `offer_tail_not_owed_records`
    (empty & quiet-non-owed slots: 100% closed),
    and `TcpLayerTopTimersBurstHost.prepare_row_payload_bound` (`.Row` `hd.len ≤ maxIpPayload`).
* **Top composition (`tcp_meets_rfc_discharged`):**
  - Instantiates `TcpLayerTopPhases.tcp_meets_rfc_of_producers` with `openActive`,
    `openPassive`, `dataArrive_live`, `closeInputs_live`, and `prepareStep_live`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopStart TcpLayerTopAssembly TcpLayerTopPhases

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

/-! ## Closed cross-cutting helpers -/

/-- `ConnectedHandshakeArrival` premise `ipVersion`, discharged unconditionally from
`TcpLayerTopDataArrivePrep.dg_addresses_spec`. -/
theorem dg_ipVersion_of_addresses
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net)) :
    ((dg.packet.val.headD 0#u8).val / 16 = 6) ↔
      (match net with | .V6 _ _ => True | .V4 _ _ => False) := by
  obtain ⟨src', dst', net', haddr', hnet', -, -, hfam⟩ :=
    TcpLayerTopDataArrivePrep.dg_addresses_spec dg
  rw [haddr] at haddr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj haddr')
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hnet')
  rcases hfam with ⟨hne, _, _, _, _, rfl⟩ | ⟨heq, _, _, _, _, rfl⟩
  · exact ⟨fun h => False.elim (hne h), fun h => h.elim⟩
  · exact ⟨fun _ => trivial, fun _ => heq⟩

/-! ## Phase 1 discharges & continuations -/

section HandshakeDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional discharge of the `listenerTimestamp` continuation required by
`TcpLayerTopHandshakeArrivalRoute.arrive_handshake_of_continuations` (`3147949c4f`),
using `RowMatchesInc.settings_reads.1` via
`TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback`. -/
theorem listenerTimestamp_of_rowMatchesInc
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (_rel : TcpTopRel mem laws config key s l h) :
    ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
        RowsInv mem laws config key s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row) := by
  intro slot row selected listen cs reads rows
  exact TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot row
    selected listen reads rows (fun _ hm => hm.settings_reads.1)

/-- Discharge of the `SynSent` Phase 1 continuation through
`TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder` and
`PrepareTotal`. Leaves only `synSentUnsent`, `synSentDue`, and `synSentProcess`. -/
theorem connected_synSent_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (synSentUnsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (TcpLayerTopHandshakeArriveBase.netSwap
            (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port
          decoded.fields.destination_port = ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (synSentDue : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (TcpLayerTopHandshakeArriveBase.netSwap
            (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port
          decoded.fields.destination_port = ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (synSentProcess : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (TcpLayerTopHandshakeArriveBase.netSwap
            (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port
          decoded.fields.destination_port = ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        TcpLayerTopHandshakeSynSentFolded.SynSentProcessGuard
          row decoded.fields.flags decoded.fields.acknowledgment →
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
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap
          (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  refine TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder rel
    (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel)) ?_
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hdg hdec huni hsy hign
    hfind hslot hss hrem
  rcases hrem with unsent | due | proc
  · exact synSentUnsent proto dg src dst net bytes decoded sy slot row haddr hnet hdg
      hdec huni hsy hign hfind hslot hss unsent
  · exact synSentDue proto dg src dst net bytes decoded sy slot row haddr hnet hdg
      hdec huni hsy hign hfind hslot hss due
  · exact synSentProcess proto dg src dst net bytes decoded sy slot row haddr hnet hdg
      hdec huni hsy hign hfind hslot hss proc

/-- Discharge of the `SynReceived` Phase 1 continuation through
`TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes`,
`TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go`, `RowMatchesInc.settings_reads.2`,
and `PrepareTotal`. (On `6a2e56f01c`, `ipVersion` and `SynRecvNonGoArm` are already
discharged upstream.) -/
theorem connected_synRecv_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (synRecvUnsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (synRecvDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (synRecvCrossingOffers : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (synRecvNoCrossSynAck : ∀ (srcA dstA : fictionet_core.addresses.Address)
      (segIn : TcpProtoSpec.SegmentIn) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
      (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false →
      ∀ {eff : U64} {sg : arrive.Seg} {reply : arrive.Reply} {next : conn.Conn Bf Rn},
      ¬ TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome { row with now := eff }
        next sg
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn
          (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival reply →
      ∀ y : Rx, y.arrival = (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn
        (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival →
        y.seg.isSynAck = true →
        crossingSynAck inc.proto y = false)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    (synRecvGoStepSyn : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn)
    (synRecvCrossing : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (srcA dstA : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (syns : Syns) (ce : Bool) (segIn : TcpProtoSpec.SegmentIn)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
      (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow}
      {back2 : Option (conn.Conn Bf Rn) → Rw} {sg : arrive.Seg} {ends : conn.Ends}
      {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
      {rs : ReceiveState} {reply : arrive.Reply} {next : conn.Conn Bf Rn},
      TcpLayerTopHandshakeSynRecvFront.SynRecvFront mem laws config key s l now srcA dstA
        net bytes syns ce segIn decoded
        (TcpLayerTopDataGeneralGoHost.takeSeg hdec) at_ row eff s0 s2 back2 sg ends →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      cs (slotRecordId at_ row) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      ∀ wr : Bool,
      (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
        Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
      ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws)
        { row with now := eff } inc.agreed inc.proto rs →
      TcpLayerTopDataGeneralRxBridge.SegRel sg (TcpLayerTopDataGeneralGoHost.takeSeg hdec) →
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes
          ends ce eff = ok (reply, next) →
      TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome { row with now := eff }
        next sg (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn
          (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival reply →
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
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap
          (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  refine TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel
    (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel))
    synRecvUnsent synRecvDue synRecvCrossingOffers synRecvNoCrossSynAck
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go
      (TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn)) ?_
    synRecvCrossing
  intro at_ row _ _ inc hm
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    challengeCountOk l (slotRecordId at_ row) row inc hm⟩

end HandshakeDischarges

/-! ## Phase 2 composition (`DataArrive`) -/

section DataDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Assemble `TcpLayerTopPhases.DataArrive` through
`TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast` (which plugs
`TcpLayerTopDataTakeFast.generalTake_of_targetsRow`), splitting the remaining
open-row work by timer readiness and row state (`Established` vs
`FinWait1`/`FinWait2`/`CloseWait`). -/
theorem dataArrive_live
    -- UNOWNED: Phase 2 transport arrival when a row timer is due at `effective`.
    (dataDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    -- UNOWNED: Phase 2 transport arrival on a quiet `Established` row.
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    -- UNOWNED: Phase 2 transport arrival on a quiet `FinWait1`/`FinWait2`/`CloseWait` row (no FIN).
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    DataArrive mem laws config key := by
  intro s l h now b rel phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel htarg ?_
  intro proto dg src dst net bytes sy ce base effective _ _ _ hb ha hn hd _ hsy hce hroute
    hrel hclk htarg'
  by_cases hdue : row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDue now b rel proto dg src dst net bytes sy ce base effective at_ row
      hb ha hn hd hsy hce hroute hrel hclk htarg' hopen hdue
  · cases hst : row.state with
    | Established =>
      exact dataQuietEst now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce hroute hrel hclk htarg' hst hdue
    | FinWait1 =>
      exact dataQuietOther now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce hroute hrel hclk htarg' (.inl hst) hdue
    | FinWait2 =>
      exact dataQuietOther now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce hroute hrel hclk htarg' (.inr (.inl hst)) hdue
    | CloseWait =>
      exact dataQuietOther now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce hroute hrel hclk htarg' (.inr (.inr hst)) hdue
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hst] at hopen

end DataDischarges

/-! ## Phase 3 composition (`CloseInputs`) -/

section CloseDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Direct checked export of `TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs`
(`6a2e56f01c`: `CloseGoInputs → CloseGoStep`, with the zero-window arm already closed). -/
theorem closeGoStep_of_inputs_live :
    TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs →
      TcpLayerTopCloseArriveClosingGo.CloseGoStep :=
  TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs

/-- Assemble `TcpLayerTopPhases.CloseInputs` from `TcpLayerTopCloseArrivalInputs.close_inputs`,
`TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener`, `RowMatchesInc.settings_reads`,
`RowMatchesInc.tw_retransmit_clear`, `TcpLayerTopCloseTwStay.time_wait_stay`,
`TcpLayerTopCloseArriveClosingArms.close_arrival_quiet`, and
`TcpLayerTopCloseArrivePeerFin.peerFin_arrival`. -/
theorem closeInputs_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    -- UNOWNED (`@row8-codec-cov` assigned): RFC 5961 challenge window count bound.
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    -- UNOWNED (`@row8-codec-cov` assigned): two `TimeWait` row facts for `time_wait_stay`.
    (twRowFacts : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (b : Bl),
      TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b)
    -- `CLAUDE-tcp-twnoroom-3`: live `TimeWait` reopen when send room = 0 and reset ring has room.
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem laws config key s l h now b)
    -- Phase 2/3 shared Go-step inputs (Codex receive + adv):
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    -- Shared crossing-SYN facts when `SND.UNA = ISS` (narrowed to `.Closing` / `.FinWait1`
    -- via `RowsInv.syn_una_iss_sync`):
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
        inc.agreed inc.proto)
    (closeCrossingSynAck : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn)
      (inc : Inc Msg), RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    -- `@tcp-closing-due`: due `Closing` & `LastAck` timer arms.
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    -- `CLAUDE-tcp-closearms` / `ClosingLastAck`: endpoint log for a `LastAck` ACK of our FIN.
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
        row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
        Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net))
          (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    -- `@tcp-peerfin` / `@tcp-closing-due`: due timer branch of a `peerFin` arrival.
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b) :
    CloseInputs mem laws config key := by
  refine TcpLayerTopCloseArrivalInputs.close_inputs total ?_
  intro s l h now b rel phase
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  exact
    { time_wait_due_listener :=
        TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener rel total hoffer
      time_wait_stay := TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts b rel phase)
      time_wait_retransmit := fun _ _ _ sel htw => by
        obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
        exact hact.2.2.2.tw_retransmit_clear htw
      time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
      time_wait_challenge := fun _ _ _ _ _ _ inc act =>
        ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2,
          challengeCountOk l _ _ inc act.2.2.2⟩
      time_wait_no_room := twNoRoom now b rel phase
      closing := fun i row hasFin sel hcl => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b rel sel (.inl hcl) hquiet
            (closeGoStep_of_inputs_live closeGoInputs)
            (fun hu L nm inc hm => unaIssCrossingOffers now row L nm inc (.inl hcl) hu hm)
            (fun L nm inc hm x hsyn => closeCrossingSynAck L nm _ inc hm x hsyn)
            (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              challengeCountOk L nm
                { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
            (fun hla => absurd (hcl.symm.trans hla) (by intro h0; cases h0))
        · exact closingDue now b rel phase i row hasFin sel hcl (Classical.not_not.mp hquiet)
      last_ack := fun i row hasFin sel hla => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b rel sel (.inr hla) hquiet
            (closeGoStep_of_inputs_live closeGoInputs)
            (fun hu => by
              obtain ⟨_, _, rows, _, _⟩ := rel.witness
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
              have hft : HasFourTuple row.state := by
                cases hst : row.state <;> simp [HasFourTuple, hst] at hla ⊢
              rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h | h | h | h <;>
                rw [h] at hla <;> cases hla)
            (fun L nm inc hm x hsyn => closeCrossingSynAck L nm _ inc hm x hsyn)
            (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              challengeCountOk L nm
                { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
            (fun _ => lastAckFinAckedLog now b i row hasFin rel sel hla hquiet)
        · exact lastAckDue now b rel phase i row hasFin sel hla (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b rel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun hu L nm inc hm => by
            obtain ⟨_, _, rows, _, _⟩ := rel.witness
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
            have hft : HasFourTuple row.state := by
              cases hst : row.state <;> simp [IsOpenDataState, HasFourTuple, hst] at hopen ⊢
            have hfw1 : row.state = .FinWait1 := by
              rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h | h | h | h
              · rw [h] at hopen; cases hopen
              · rw [h] at hopen; cases hopen
              · exact h
              · rw [h] at hopen; cases hopen
            exact unaIssCrossingOffers now row L nm inc (.inr hfw1) hu hm)
          (fun L nm inc hm x hsyn => closeCrossingSynAck L nm _ inc hm x hsyn)
          (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
            challengeCountOk L nm
              { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
          (fun hdue => peerFinDue now b rel phase i row sel hopen hdue) }

end CloseDischarges

/-! ## Phase 4 composition (`PrepareStep`) -/

section TimersDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Assemble `TcpLayerTopPhases.PrepareStep`:
* Immediate owed-queue head (`s.owed_len > 0` and unblocked): 100% closed by
  `TcpLayerTopTimersProgressWrap.prepare_owed_reset_step`.
* Empty / deferred-owed host scan: routed through `prepare_records_of_offers`,
  discharging empty slots & quiet-non-owed slots (`offer_of_not_due` +
  `offer_tail_not_owed_records`), all `o = none` obligations
  (`TcpLayerTopTimersFinished.prepare_none_continuations`), and `.Row` header
  payload bounds (`TcpLayerTopTimersBurstHost.prepare_row_payload_bound`). -/
theorem prepareStep_live
    -- UNOWNED (Phase 4): backoff / R2 / ECN-release tick history inputs
    -- (`TcpLayerTopTimersTickRtoOk.offer_due_records` / `tick_records`).
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    -- UNOWNED (Phase 4): deferred first-send retransmit-timeout tick receipt.
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    -- UNOWNED (Phase 4): `Tcp.offer` on occupied slot when timer is due or `row.owes = true`.
    (timerOfferRow : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      (s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = TcpLayerTopTimersChosen.effNow s now)) →
      (∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
        {cs0 : Nat → List (Inc Msg)} (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
        TcpTopRel mem laws config key s0 l0 h0 →
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs0 →
        SlotSome mem s0 j r0 →
        TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs0 j r0
          (TcpLayerTopTimersChosen.effNow s0 now0)) →
      TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key →
      ∀ count, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      ∀ asked current prior i (row : conn.Conn Bf Rn),
        (asked = now ∨ asked = TcpLayerTopTimersChosen.effNow s now) →
        TcpTopRel mem laws config key current (l ++ prior) h → i < count →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row) →
        ((row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow current asked).val ∧
          row.timers.wake.val < seq.FAR.val) ∨ row.owes = true) →
        let r := tcpHostForm config.receive_bytes key
        ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
          TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
          r.At (r.clock l now) events ∧
          OnTime r (l ++ prior) events (r.clock l now) (r.clock l now))
    -- UNOWNED (Phase 4): `Layer.emit` when `prepare` selects `.Row`.
    (timerRowEmit : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    -- UNOWNED (Phase 4): `Layer.unsent` when `prepare` selects `.Row`.
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    -- UNOWNED (Phase 4): `Layer.deferred` when `prepare` selects `.Row`.
    (timerRowDeferred : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es') h ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    -- UNOWNED (Phase 4): `.Reset` fallback when queue was empty or deferred-owed.
    (timerResetColdFallback : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      (s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = TcpLayerTopTimersChosen.effNow s now)) →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Reset →
      TcpTopRel mem laws config key s' (l ++ es) h →
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          TcpTopRel mem laws config key s'' (l ++ es ++ es')
            (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es') h ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) :
    PrepareStep mem laws config key := by
  intro s l h now rel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ TcpLayerTopTimersChosen.effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_owed_reset_step mem now rel hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = TcpLayerTopTimersChosen.effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 := Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_records_of_offers mem now rel count counted (by
        intro r asked current prior i hasked currRel inside
        obtain ⟨found, back, read, mutRead⟩ := laws.rows.1 current.rows i
        cases found with
        | none =>
          refine ⟨none, current, [], ?_, (by simpa only [List.append_nil] using currRel),
            (fun _ hmem => by cases hmem), (fun hrec => by simpa only [List.append_nil] using hrec)⟩
          unfold Tcp.offer
          rw [mutRead, bind_ok]
          simp only [uncurry_apply_pair, laws.rows.2.2.2 current.rows i back mutRead]
        | some row =>
          by_cases hdueOrOwes :
              (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow current asked).val ∧
                row.timers.wake.val < seq.FAR.val) ∨ row.owes = true
          · exact timerOfferRow now rel hrem timerTickRecordInputs timerTickDeferredReceipt
              count counted asked current prior i row hasked currRel inside read hdueOrOwes
          · have hnotDue : row.timers.wake < seq.FAR →
                TcpLayerTopTimersChosen.effNow current asked < row.timers.wake := fun hfar =>
              Nat.lt_of_not_ge (fun hle => hdueOrOwes (Or.inl ⟨hle, hfar⟩))
            have hnotOwes : row.owes = false := Bool.eq_false_iff.mpr (fun htr => hdueOrOwes (Or.inr htr))
            obtain ⟨csC, readsC, rowsC, nbC, dueC⟩ := currRel.witness
            obtain ⟨cntC, countedC, _⟩ := rowsC.count_ok
            have hboundC : i < cntC := by
              change i.val < cntC.val
              by_contra hge
              have hab := laws.rows.2.2.1 current.rows cntC i countedC (Nat.le_of_not_lt hge)
              rw [read] at hab; cases TcpLayerArrive.ok_inj hab
            obtain ⟨tailEq, _, keptTail, _, _, _, _, _, _⟩ :=
              TcpLayerTopTimersProgress.offer_tail_not_owed_records mem asked currRel readsC rowsC
                nbC dueC ⟨cntC, countedC, hboundC, read⟩ mutRead hnotOwes
            refine ⟨none, _, [],
              (TcpLayerTopTimersProgress.offer_of_not_due mem asked mutRead hnotDue).trans tailEq,
              (by simpa only [List.append_nil] using keptTail),
              (fun _ hmem => by cases hmem), (fun hrec => by simpa only [List.append_nil] using hrec)⟩)
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback now hd rel hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow, trivial, onTime,
          timerRowEmit now hd at_ rel run hrow kept,
          timerRowUnsent now hd at_ rel run hrow kept,
          timerRowDeferred now hd at_ rel run hrow kept⟩
    · intro eq
      subst o
      exact TcpLayerTopTimersFinished.prepare_none_continuations mem now rel run kept onTime

end TimersDischarges

/-! ## Top assembly over the clean discharges (`tcp_meets_rfc_discharged`) -/

/-- Live composition of `TcpLayerTop.tcp_meets_rfc` through
`TcpLayerTopPhases.tcp_meets_rfc_of_producers` plugging in all checked producers on
`478319df08` that do not import the two remaining pre-existing broken modules
(`TcpLayerTopHandshakeArriveIcmpEnd` and `TcpLayerTopDataPhase`). -/
theorem tcp_meets_rfc_discharged {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    -- External upstream red (`TcpLayerTopHandshakeArriveIcmpEnd.lean:2577,2614`):
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    -- `TcpLayerTopHandshakeArrivalRoute` (depends on `ArriveIcmpEnd`; receives
    -- `listenerTimestamp_of_rowMatchesInc`, `connected_synSent_live`, `connected_synRecv_live`):
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    -- Cross-phase challenge window bound (`@row8-codec-cov` assigned):
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    -- Phase 2 open-row arrival leaves (UNOWNED):
    (dataDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after ((l ++ prelude) ++ es)
            (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after ((l ++ prelude) ++ es)
            (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after ((l ++ prelude) ++ es)
            (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    -- Phase 3 remaining leaves:
    (twRowFacts : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h → IsPhase3Arrival mem s b →
      TcpLayerTopCloseTwStay.TwRowFacts mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l b)
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b → ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
        inc.agreed inc.proto)
    (closeCrossingSynAck : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn)
      (inc : Inc Msg),
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false)
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b → ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b → ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
        config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
        row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
        Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net))
          (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b → ∀ i row,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    -- Phase 4 remaining leaves:
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs ⟨hBuf, hRuns, hRows, hOwed⟩ config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRow : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      (s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = TcpLayerTopTimersChosen.effNow s now)) →
      (∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
        {cs0 : Nat → List (Inc Msg)} (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s0 l0 h0 →
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs0 →
        SlotSome mem s0 j r0 →
        TcpLayerTopTimersTickRtoOk.TickRecordInputs ⟨hBuf, hRuns, hRows, hOwed⟩ config key cs0 j r0
          (TcpLayerTopTimersChosen.effNow s0 now0)) →
      TcpLayerTopTimersTickRtoOk.TickDeferredReceipt ⟨hBuf, hRuns, hRows, hOwed⟩ config key →
      ∀ count, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      ∀ asked current prior i (row : conn.Conn Bf Rn),
        (asked = now ∨ asked = TcpLayerTopTimersChosen.effNow s now) →
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key current (l ++ prior) h → i < count →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row) →
        ((row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow current asked).val ∧
          row.timers.wake.val < seq.FAR.val) ∨ row.owes = true) →
        let r := tcpHostForm config.receive_bytes key
        ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key next ((l ++ prior) ++ events) h ∧
          r.At (r.clock l now) events ∧
          OnTime r (l ++ prior) events (r.clock l now) (r.clock l now))
    (timerRowEmit : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es) h →
      ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es')
          (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (timerRowDeferred : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es) h →
      ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es') h ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (timerResetColdFallback : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      (s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = TcpLayerTopTimersChosen.effNow s now)) →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Reset →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es) h →
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es')
            (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'' (l ++ es ++ es') h ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hprep : PrepareStep mem laws config key :=
    prepareStep_live timerTickRecordInputs timerTickDeferredReceipt timerOfferRow
      timerRowEmit timerRowUnsent timerRowDeferred timerResetColdFallback
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprep now rel
    exact ⟨o, s', run⟩
  exact TcpLayerTopPhases.tcp_meets_rfc_of_producers mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (dataArrive_live dataDue dataQuietEst dataQuietOther)
    (closeInputs_live hprepTotal challengeCountOk twRowFacts twNoRoom
      closeGoInputs peerFinGoInputs unaIssCrossingOffers closeCrossingSynAck
      closingDue lastAckDue lastAckFinAckedLog peerFinDue)
    hprep

#print axioms dg_ipVersion_of_addresses
#print axioms listenerTimestamp_of_rowMatchesInc
#print axioms connected_synSent_live
#print axioms connected_synRecv_live
#print axioms dataArrive_live
#print axioms closeGoStep_of_inputs_live
#print axioms closeInputs_live
#print axioms prepareStep_live
#print axioms tcp_meets_rfc_discharged

end TcpLayerTopAssemblyDischarges
