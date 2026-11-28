import TcpLayerTopPhases
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopHandshakeOpen
import TcpLayerTopHandshakeArriveIcmpEnd
import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstReact
import TcpLayerTopHandshakeSynSentCrossingCompose
import TcpLayerTopHandshakeSynSentEstTextCompose
import TcpLayerTopHandshakeSynSentCompose
import TcpLayerTopHandshakeSynRecvConnected
import TcpLayerTopHandshakeSynRecvUnsentRoute
import TcpLayerTopHandshakeSynRecvProcGo
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopHandshakeSynRecvSynCheck
import TcpLayerTopHandshakeSynRecvDue
import TcpLayerTopDataPhaseSelect
import TcpLayerTopDataArrivePrep
import TcpLayerTopDataArriveDueClose
import TcpLayerTopDataArriveDueKeep
import TcpLayerTopDataArriveQuiet
import TcpLayerTopCloseArrivalInputs
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopCloseTwStay
import TcpLayerTopCloseArriveTwNoRoom
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopCloseArriveClosingDueSurvive
import TcpLayerTopCloseArriveLastAckFinLog
import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopCloseArrivePeerFinDue
import TcpLayerTopCloseArriveUnaIssOffers
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersFinished
import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickDeferredReceipt
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersPrepareCompose
import TcpLayerTopDataCloseDueCompose

/-! # Landable `tcp_meets_rfc` Discharges & Live Composition (`rel/main-candidate` `8ba668cdcd`)

Standalone, zero-`sorry` donor module compiling cleanly against `rel/main-candidate`
(`8ba668cdcd`) without importing the two remaining external pre-existing red modules
(`TcpLayerTopHandshakeArriveIcmpEnd` via `TcpLayerTopHandshakeArrivalRoute`, and
`TcpLayerTopDataPhase`).

## Concrete discharges & compositions included here
* **Phase 1 (`listenerTimestamp_of_rowMatchesInc`, `connected_synSent_live`,
  `arrive_synSent_synAck_bare_live`, `synRecvGoStepSyn_discharge`,
  `synRecvProcArmTaken_of_go`, `connected_synRecv_live`):**
  - `listenerTimestamp` (`TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback`)
    discharged unconditionally from `RowMatchesInc.settings_reads.1`.
  - `dg_ipVersion_of_addresses` from `TcpLayerTopDataArrivePrep.dg_addresses_spec`.
  - `connected_synSent_of_process` combines the SYN-SENT timer, unsent, and
    selected process paths, using the path room, crossing row, SYN-SENT
    facts, SYN,ACK reaction, and text arrival inputs.
  - `connected_synRecv_of_routes` wired with `owes_prepare_of_owed_pos_of_prepare_total`,
    `TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due` (`80f8b1ead5`, discharging `H02.5`
    `synRecvDue`'s `tickInputs`, `prepareAfter`, `twChallenge`, `hco`, `hnc`, `hchallenge`,
    and `hprocTaken`),
    `synRecvProcArm_of_go (synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn_discharge)`
    (`SynRecvGoStepSyn` discharged unconditionally via
    `TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process`, `c958fd9424`),
    and `RowMatchesInc.settings_reads.2`.
* **Phase 2 (`data_kept_arm_live`, `dataDue_live`, `dataArrive_live`):**
  - Wires `TcpLayerTopDataArriveDueClose.dataDue_of_arms` (`66845b8311`),
    `TcpLayerTopDataArriveDueKeep` (`f01db729c1`), and
    `TcpLayerTopDataArriveQuiet.dataQuietEst_live` / `dataQuietOther_live` /
    `dataArrive_of_due_and_go` (`996ca4cb86`) into `dataArrive_live`, eliminating
    `dataQuietEst` and `dataQuietOther` in favor of `DataQuietGoInputs` (sharing
    `challengeCountOk` and `unaIssCrossingOffers`).
* **Phase 3 (`closeGoStep_of_inputs_live`, `closingDue_live`, `lastAckDue_live`,
  `lastAck_fin_acked_closed_live`, `peerFinDue_live`, `closeInputs_live`):**
  - `TcpLayerTopCloseArrivalInputs.close_inputs` (`prepare_owed`, `time_wait_due`),
    `TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener` (discharged via
    `RowMatchesInc.settings_reads.1`), `RowMatchesInc.tw_retransmit_clear`,
    `RowMatchesInc.settings_reads.1` (`time_wait_timestamp`),
    `RowMatchesInc.settings_reads.2` (reducing challenge checks to `challengeCountOk`),
    `TcpLayerTopCloseTwStay.time_wait_stay` (reducing `time_wait_stay` to `TwRowFacts`,
    and eliminating `TwRowFacts` on `TcpTopInvPlus` via `twRowFacts_of_tcpTopInvPlus`,
    `37fd05c40a`),
    `TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room` (`e226644ec2`, eliminating `twNoRoom`),
    `TcpProtoSpec.crossingSynAck_false_of_synchronized` (`add5b763dc` / `870ae45fda`,
    eliminating `closeCrossingSynAck`),
    `TcpLayerTopCloseArriveClosingArms.close_arrival_quiet`,
    `TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed` (`abd0126810`),
    `TcpLayerTopCloseArriveClosingDueClose` (`763008b35d`) +
    `TcpLayerTopCloseArriveClosingDueSurvive` (`5d6da60fdd`, eliminating `closingDue`,
    `lastAckDue`, `closingDueSurvive`, and `lastAckDueSurvive`, leaving only
    `closingDueDeferredControl`),
    `TcpLayerTopCloseArrivePeerFin.peerFin_arrival` + `peerFinGoStep_of_inputs`, and
    `TcpLayerTopCloseArrivePeerFinDue.peerFinDue_of_arms` (`63573c4838`, reducing `peerFinDue`
    to `PeerFinDeferredControl` and `PeerFinKeptArm`).
* **Phase 4 (`dueOfferReceipt_of_tickInputs`, `prepare_records_of_offers_at_prior`,
  `prepareStep_live`, `prepareStep_of_offerResidual_live`):**
  - `TcpLayerTopTimersProgressWrap.prepare_owed_reset_step` (immediate owed-reset queue: 100% closed),
    `TcpLayerTopTimersOfferRow.offer_row_records_at_prior` (`33dea911f4` + `75c4c637d2`,
    discharging `H19` `timerOfferRow` via `dueOffer_of_tick_inputs` and
    `offerRowInputs_of_residual` into `IdleRestartReceipt` and `OfferRowResidual`),
    `TcpLayerTopTimersRowDeferred.timerRowDeferred_live` (`1a86d7f5ed`, eliminating `H22`
    `timerRowDeferred` completely),
    `TcpLayerTopTimersFinished.prepare_none_continuations` (`o = none`: 100% closed),
    `TcpLayerTopTimersColdReset.timerResetColdFallback_live` (`5ef0b49d09`, eliminating
    `H23` `timerResetColdFallback` completely),
    `TcpLayerTopTimersRowEmit.timer_row_emit` (`3cde7b3ca1`, reducing `timerRowEmit` to
    `RowEmitInputs`),
    and `TcpLayerTopTimersBurstHost.prepare_row_payload_bound` (`.Row` `hd.len ≤ maxIpPayload`).
* **Top compositions (`tcp_meets_rfc_discharged`, `tcp_meets_rfc_plus_of_close_plus`,
  `tcp_meets_rfc_plus_of_producers`, `tcp_meets_rfc_plus_discharged`):**
  - Instantiates `TcpLayerTopPhases.tcp_meets_rfc_of_producers` over both bare `TcpTopRel`
    and `TcpTopInvPlus` (`TcpLayerTopRowsInvPlus`, where `twRowFacts` is eliminated by
    `twRowFacts_of_tcpTopInvPlus`, `timerTickRecordInputs` is reduced to
    `TickRecordResidual` by `TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus`
    (`dfbb2bdaf4`), `.ProbeDue` arrivals are discharged by
    `TcpLayerTopRowsInvPlusArrive.arrive_probe_due_plus` (`0e492f84d2`), and `Send`,
    `Receive`, `Close`, and `Abort` calls are discharged by `call_send_plus`,
    `call_receive_plus`, `call_close_plus` (`9d4b1d5d4b`), and `call_abort_plus`
    (`f768ca2744`)).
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

/-- Direct checked export of `TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of`
(composes `SynAckTextArriveOk` from `textOut_arriveOk`, `finIn_arriveOk`, and the
four remaining URG / zero-window-FIN leaves), its row facts from the row records
(`synSentFactsOk_of_records`). -/
theorem synAckTextArriveOk_live
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (procRow : TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk)
    (finZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.finZeroLeaf)
    (urgText : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgTextLeaf)
    (urgZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgZeroLeaf)
    (urgFin : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgFinLeaf) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react procRow
    finZero urgText urgZero urgFin

/-- Discharge the SYN-SENT continuation through the selected process and timer paths,
wiring `TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of` and
`TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of`, the SYN-SENT row
facts (`SynSentFactsOk`, `CrossingSynSentExtra`) from the row records
(`synSentFactsOk_of_records`, `crossingSynSentExtra_of_records`). -/
theorem connected_synSent_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (timerTickRecordInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now0 : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      SlotSome mem s0 i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s0 now0))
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
    (afterTick : TcpLayerTopHandshakeSynSentProcess.SynSentAfterTickOk mem laws config key s h
      now)
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (procRow : TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk)
    (finZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.finZeroLeaf)
    (urgText : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgTextLeaf)
    (urgZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgZeroLeaf)
    (urgFin : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgFinLeaf)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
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
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopHandshakeSynSentCompose.connected_synSent_of_process now H prepareTotal
    synSentUnsent
    (fun _ _ _ reads _ slotSome _ =>
      timerTickRecordInputs now H.toRel reads slotSome)
    afterTick pathRoom
    (TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of
      TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
      TcpLayerTopHandshakeSynSentCrossingCompose.crossingSynSentExtra_of_records)
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react
    (synAckTextArriveOk_live react procRow finZero urgText urgZero urgFin) stampsOff

/-- Direct checked export of `TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare`
(`b006c59a42`: quiet sent `SYN-SENT` bare `<SYN,ACK>` arrival moving the row to
`ESTABLISHED` with no reply). -/
theorem arrive_synSent_synAck_bare_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentEstArrive.SynSentSynAckBareGuard mem row decoded bytes)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare H target state sent quiet
    controls TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react

/-- Direct checked export of `TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_rowsInvPlus`
(`b8ae6aa185`: `SynSentFacts` and `RowSackCong` of a live `SYN-SENT` row from `RowsInvPlus`). -/
theorem synSentFacts_of_rowsInvPlus_live
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (H : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (list : cs (slotRecordId at_ row) = init ++ [inc]) :
    TcpLayerTopHandshakeSynSentEstArrive.SynSentFacts row inc ∧
      TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
  TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_rowsInvPlus H slot state list

/-- `TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn` is impossible: RFC 5961 SYN check
(`TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process`) forbids `.process`
for any non-RST segment with `SYN = true` in `.SynReceived`. -/
theorem synRecvGoStepSyn_discharge : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    _ _ _ _ _ _ _ hsr _ hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hflags hact _ _ hsyn
  have h4t : HasFourTuple row.state := by simp [HasFourTuple, hsr]
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]
    simp [rowPhase, hsr]
  have htw : timeWait inc.agreed inc.proto = false := by
    rw [(hm.state_sync h4t).1]
    simp [hsr]
  exact False.elim
    ((TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process
      (tcpLocalConfigOf config.receive_bytes key) rfl inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival .process false [] none)
      hph htw (hact false [] none) hsyn hflags.1) rfl)

/-- `TcpLayerTopHandshakeSynRecvDue.SynRecvProcArmTaken` from `SynRecvGoStep`
(same proof as `TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go`, returning
`TakenArriveObl` directly). -/
theorem synRecvProcArmTaken_of_go
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) :
    TcpLayerTopHandshakeSynRecvDue.SynRecvProcArmTaken := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hgen hverd hflags hact hstep
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  · obtain rfl := hg hgoS
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRows hNB hDue hslot hsr hcs_nm
      hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hgen hverd
      hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    have harr := htake_arr _ _
      (TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
    obtain ⟨_, hb, _, _, _, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
        hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
    obtain ⟨hR1, hAt, hOT⟩ :=
      TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (b := .Upward (.Transport proto dg))
        hRel hR hRows hNB hDue hslot hft hcs_nm hm hb hout
        (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
        F.owed F.owed_start F.owed_len F.key_eq F.turn
        (by
          show (c'.reports.pending || s2.reports_owed) =
            (s.reports_owed || row.reports.pending || c'.reports.pending)
          rw [F.reports_owed]
          cases hp : row.reports.pending with
          | false => cases c'.reports.pending <;> cases s.reports_owed <;> rfl
          | true =>
            cases hro : s.reports_owed with
            | true => cases c'.reports.pending <;> rfl
            | false =>
              have := hRel.host_queue.reports_owed_sound hro at_ row hslot
              rw [hp] at this; cases this)
        F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    exact ⟨_, _, harr, hR1, hAt, hOT⟩
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    exact absurd (TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem)
      { row with now := eff } hsr timedSlot sg sack sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS

/-- Discharge of the `SynReceived` Phase 1 continuation through
`TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes`,
`TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route`,
`TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due_sent`,
`TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go`, `synRecvGoStepSyn_discharge`,
`RowMatchesInc.settings_reads.2`, and `PrepareTotal`. -/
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
    (timerTickRecordInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now0 : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      SlotSome mem s0 i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s0 now0))
    (synRecvUnsentFresh : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived → row.send.max = row.send.iss →
      row.recv.edge.val - row.recv.next.val ≤ 65535 ∧
        row.incarnation.send_cold.crossing ≠ .Awaited)
    (synRecvUnsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvAwaited : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (synRecvDueTwStay : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
      {c' : conn.Conn Bf Rn} {rx : Rx} {clk : U64},
      TcpTopRel mem laws config key after l' h →
      ActiveRowInc mem laws after cs' l' slot current inc →
      current.state = .TimeWait →
      TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc rx →
      TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc rx)
    (synRecvDueTwNoRoom : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopRel mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem laws config key after l' h (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopRel mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (TcpLayerTopTimersChosen.effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
        (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      after.clock = TcpLayerTopTimersChosen.effNow s now →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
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
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem after slot current → current.state = .SynReceived →
        current.incarnation.send_cold.crossing = .Awaited →
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
          (TcpLayerTopTimersChosen.effNow s now) (.Upward (.Transport proto dg)))
    (synRecvNoCrossSynAck : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)}
      (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s0 at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing ≠ .Awaited → ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l0 (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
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
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel)
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn_discharge
  have hchallenge : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row →
      row.state = .SynReceived → ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
    intro at_ row _ _ inc hm
    exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
      challengeCountOk l (slotRecordId at_ row) row inc hm⟩
  have hdue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
    intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr hwake
    by_cases hsent : row.send.iss.val < row.send.max.val
    · exact TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due_sent rel hprep
        { tickInputs := fun _ _ _ reads _ slotSome _ =>
            timerTickRecordInputs now rel reads slotSome
          twStay := synRecvDueTwStay
          twChallenge := fun _ hact _ =>
            ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
              challengeCountOk _ _ _ _ hact.2.2.2⟩
          twNoRoom := synRecvDueTwNoRoom
          twTakenEmptyQueue := synRecvDueTwTakenEmptyQueue
          prepareAfter := fun rel' pos =>
            TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
              (TcpLayerTopTimersChosen.effNow s now) rel' pos
              (prepareTotal (TcpLayerTopTimersChosen.effNow s now) rel')
          awaitedTaken := synRecvDueAwaitedTaken
          hco := fun _ _ _ _ hsr' _ hm =>
            hm.crossing_offers (by rw [hsr']; trivial)
          hnc := fun _ slotSome hsr' hawaited hm hpassive =>
            synRecvNoCrossSynAck _ _ slotSome hsr' hawaited _ hm hpassive
          hchallenge := fun _ _ _ hm =>
            ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              challengeCountOk _ _ _ _ hm⟩
          hprocTaken := synRecvProcArmTaken_of_go hgo }
        proto dg src dst net bytes decoded sy slot row
        haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩
    · exact synRecvUnsentDue proto dg src dst net bytes decoded sy slot row
        haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨Nat.le_of_not_gt hsent, hwake⟩
  exact TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel hprep
    (TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route rel hprep hdue synRecvUnsentFresh hchallenge)
    hdue
    synRecvAwaited
    (fun _ _ _ hsr _ _ _ _ _ hm =>
      hm.crossing_offers (by rw [hsr]; trivial))
    (fun at_ row slotSome hsr hawaited inc hm hpassive =>
      synRecvNoCrossSynAck at_ row slotSome hsr hawaited inc hm hpassive)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo)
    hchallenge

/-- Extract the RFC 5961 challenge window count bound from `RowsInvPlus` on a four-tuple slot
(`3a4e8e69d5`). -/
theorem challengeCount_of_rowsInvPlus_live
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val :=
  ((rowsPlus.reads slot last).challenge_sync four).2 config.receive_bytes key

/-- Unsent `SYN-RECEIVED` route (`TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route`,
) with `hfresh` (`RowReads.unsent_wnd` + `RowReads.unsent_crossing`, no ISS
value premise) and `hchallenge` (`RowReads.challenge_sync`) discharged from `RowReads`. -/
theorem synRecvUnsent_of_rowReads_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (due : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)) :
    TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) :=
  TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route rel prepare due
    (fun at_ row selected state hmax => by
      obtain ⟨_, _, hRows, _, _⟩ := rel.witness
      have four : HasFourTuple row.state := by rw [state]; trivial
      obtain ⟨inc, _, hm, _⟩ :=
        TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows selected four
      have hr := rowReads l (slotRecordId at_ row) row inc four hm
      exact ⟨hr.unsent_wnd state hmax, hr.unsent_crossing state hmax⟩)
    (fun at_ row _ hsr inc hm => by
      have four : HasFourTuple row.state := by rw [hsr]; trivial
      exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
        ((rowReads l (slotRecordId at_ row) row inc four hm).challenge_sync four).2
          config.receive_bytes key⟩)

/-- `connected_synRecv_live` with `unsent_route`, `challengeCountOk`, and
`synRecvNoCrossSynAck` discharged from `RowReads`  and `synRecvCrossingOffers`
discharged from `RowMatchesInc.crossing_offers`. -/
theorem connected_synRecv_live_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (timerTickRecordInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now0 : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      SlotSome mem s0 i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s0 now0))
    (synRecvUnsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvAwaited : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (synRecvDueTwStay : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
      {c' : conn.Conn Bf Rn} {rx : Rx} {clk : U64},
      TcpTopRel mem laws config key after l' h →
      ActiveRowInc mem laws after cs' l' slot current inc →
      current.state = .TimeWait →
      TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc rx →
      TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc rx)
    (synRecvDueTwNoRoom : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopRel mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem laws config key after l' h (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopRel mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (TcpLayerTopTimersChosen.effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
        (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      after.clock = TcpLayerTopTimersChosen.effNow s now →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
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
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem after slot current → current.state = .SynReceived →
        current.incarnation.send_cold.crossing = .Awaited →
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
          (TcpLayerTopTimersChosen.effNow s now) (.Upward (.Transport proto dg)))
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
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
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel)
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn_discharge
  have hdue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
    intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr hwake
    by_cases hsent : row.send.iss.val < row.send.max.val
    · exact TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due_sent rel hprep
        { tickInputs := fun _ _ _ reads _ slotSome _ =>
            timerTickRecordInputs now rel reads slotSome
          twStay := synRecvDueTwStay
          twChallenge := fun _ hact htw =>
            have four : HasFourTuple _ := by rw [htw]; trivial
            ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
              ((rowReads _ _ _ _ four hact.2.2.2).challenge_sync four).2 config.receive_bytes key⟩
          twNoRoom := synRecvDueTwNoRoom
          twTakenEmptyQueue := synRecvDueTwTakenEmptyQueue
          prepareAfter := fun rel' pos =>
            TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
              (TcpLayerTopTimersChosen.effNow s now) rel' pos
              (prepareTotal (TcpLayerTopTimersChosen.effNow s now) rel')
          awaitedTaken := synRecvDueAwaitedTaken
          hco := fun _ _ _ _ hsr' _ hm =>
            hm.crossing_offers (by rw [hsr']; trivial)
          hnc := fun _ _ hsr' hawaited hm hpassive =>
            have four : HasFourTuple _ := by rw [hsr']; trivial
            (rowReads _ _ _ _ four hm).crossing_taken hsr' hpassive hawaited
          hchallenge := fun _ _ hsr' hm =>
            have four : HasFourTuple _ := by rw [hsr']; trivial
            ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              ((rowReads _ _ _ _ four hm).challenge_sync four).2 config.receive_bytes key⟩
          hprocTaken := synRecvProcArmTaken_of_go hgo }
        proto dg src dst net bytes decoded sy slot row
        haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩
    · exact synRecvUnsentDue proto dg src dst net bytes decoded sy slot row
        haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨Nat.le_of_not_gt hsent, hwake⟩
  refine TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel hprep
    (synRecvUnsent_of_rowReads_live now rel hprep rowReads hdue)
    hdue
    synRecvAwaited
    (fun _ _ _ hsr _ _ _ _ _ hm =>
      hm.crossing_offers (by rw [hsr]; trivial))
    (fun _ _ _ hsr hawaited _ hm hpassive =>
      have four : HasFourTuple _ := by rw [hsr]; trivial
      (rowReads _ _ _ _ four hm).crossing_taken hsr hpassive hawaited)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo) ?_
  intro at_ row _ hsr inc hm
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    ((rowReads l (slotRecordId at_ row) row inc four hm).challenge_sync four).2
      config.receive_bytes key⟩

end HandshakeDischarges

/-! ## Phase 2 composition (`DataArrive`) -/

section DataDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpLayerTopDataArriveDueClose.DataKeptArm` threading `DestinationUnicast b` and
`¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val)`
into `dataQuietEst`, `dataQuietOther`, and `dataStillDue` (wrapping the public lemmas of
`TcpLayerTopDataArriveDueKeep`). -/
theorem data_kept_arm_live
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArriveCommon.DestinationUnicast b →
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
        ¬ (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base effective).val ∧
          row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArriveCommon.DestinationUnicast b →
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
        ¬ (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base effective).val ∧
          row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataStillDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArriveCommon.DestinationUnicast b →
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
        base.clock.val ≤ effective.val →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TcpLayerTopDataArriveDueClose.DataKeptArm mem laws config key := by
  intro s l h now b at_ row net bytes sy ce rows after1 cT0 events cs' _ _ openRow due unicast relS
    hex targetS publicRun hstep htick frame curSlot curState rel1 _ rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : TcpLayerTopTimersChosen.effNow base now = TcpLayerTopTimersChosen.effNow s now := by
    rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : TcpLayerTopTimersChosen.stepped base now =
      { base with clock := TcpLayerTopTimersChosen.effNow base now } := by
    unfold TcpLayerTopTimersChosen.stepped TcpLayerTopTimersChosen.effNow
    split_ifs <;> rfl
  have heffT : (TcpLayerTopTimersChosen.effNow base now).val =
      (tcpHostForm config.receive_bytes key).clock l now := by
    rw [TcpLayerTopTimersChosen.effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have slotC : SlotSome mem (TcpLayerTopTimersChosen.stepped base now) at_ row := by
    rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ :=
    laws.rows.1 (TcpLayerTopTimersChosen.stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := TcpLayerTopDataArriveDueKeep.open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (TcpLayerTopDataArriveDueKeep.open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
        then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn)
      (TcpLayerTopTimersChosen.effNow base now) hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hrun : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow base now) cT := by
    unfold TcpLayerTopTimersTickTake.TickRun
    simp only [show ((row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val) ∨
      (TcpLayerTopTimersChosen.effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true))
      from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := TcpLayerTopTimersTickTake.tick_row_for_take_spec mem
    (TcpLayerTopTimersChosen.stepped base now) at_
    (TcpLayerTopTimersChosen.effNow base now) row cT backC hmutC hrun
  have hbl : TcpLayerTopTimersTickTake.backToListen row.state cT.state = false := by
    rcases TcpLayerTopDataArriveDueKeep.open_cases openRow with hs | hs | hs | hs <;>
      simp [TcpLayerTopTimersTickTake.backToListen, hs]
  rw [hbl] at htickC
  simp only [Bool.false_eq_true, ↓reduceIte] at htickC
  obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
  have hclk1 : after1.clock = TcpLayerTopTimersChosen.effNow base now :=
    frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (TcpLayerTopTimersChosen.stepped base now).rows at_
    row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]
    simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1
  obtain rfl := TcpLayerScoreboard.ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur
  obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
        hslot) h4t
  have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
        cSlot1) (TcpLayerTopDataArriveDueKeep.open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (TcpLayerTopTimersChosen.effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [TcpLayerTopTimersChosen.effNow_val]
    omega
  have hstepA : ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn).now.val
      ≤ (TcpLayerTopTimersChosen.effNow base now).val := by
    show (if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now).val ≤ _
    by_cases hgt : TcpLayerTopTimersChosen.effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn)
    cT (TcpLayerTopTimersChosen.effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT (TcpLayerTopTimersChosen.effNow base now) prem1 open1 hnow1 hset1 hka1
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (TcpLayerTopTimersChosen.stepped base now) net' sp dp =
        ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine TcpLayerTopDataArriveDueKeep.find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC,
        TcpLayerTopDataArriveDueKeep.matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  have hroute1 : (if ce then after1 = after1 ∧
        TcpLayerTopTimersChosen.effNow base now = TcpLayerTopTimersChosen.effNow base now
      else TcpLayerTopDataGeneralDefs.TcpObsEq mem after1
          (if TcpLayerTopTimersChosen.effNow base now > after1.clock
            then { after1 with clock := TcpLayerTopTimersChosen.effNow base now } else after1) ∧
        TcpLayerTopTimersChosen.effNow base now =
          (if TcpLayerTopTimersChosen.effNow base now > after1.clock
            then TcpLayerTopTimersChosen.effNow base now else after1.clock)) := by
    cases ce with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← hclk1]
      split <;> exact ⟨TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem after1, rfl⟩
  obtain ⟨relP, atP, onP, clockP⟩ :=
    TcpLayerTopDataArriveDueKeep.prelude_step rel1 hclk1 ce _ rfl
  have heffAfter1 :
      (TcpLayerTopTimersChosen.effNow after1 (TcpLayerTopTimersChosen.effNow base now)).val =
        (TcpLayerTopTimersChosen.effNow base now).val := by
    rw [TcpLayerTopTimersChosen.effNow_val, hclk1, Nat.max_self]
  have notdue : ¬ (cT.timers.persist.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤
          (TcpLayerTopTimersChosen.effNow after1 (TcpLayerTopTimersChosen.effNow base now)).val ∧
        cT.timers.wake.val < seq.FAR.val) := by
    rw [heffAfter1]
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := (nb1.time_wait_only at_ cT cSlot1
      (TcpLayerTopDataArriveDueKeep.open_ne open1).2.1).1
    have hka' : ¬ (cT.keep_alive_at.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.keep_alive_at.val < seq.FAR.val) := hka1
    rw [hTW] at sWake
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val then
      dataStillDue (TcpLayerTopTimersChosen.effNow base now) b rel1 unicast proto dg src dst net
        bytes sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy hce
        (le_of_eq (congrArg UScalar.val hclk1)) relP clockP targets1 open1 hfixed hper
    else
      match TcpLayerTopDataArriveDueKeep.open_cases open1 with
      | .inl hs =>
        dataQuietEst (TcpLayerTopTimersChosen.effNow base now) b rel1 unicast proto dg src dst net
          bytes sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
      | .inr hs =>
        dataQuietOther (TcpLayerTopTimersChosen.effNow base now) b rel1 unicast proto dg src dst net
          bytes sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
  have hclk0 : Tcp.step_clock mem base now =
      ok (TcpLayerTopTimersChosen.effNow base now,
        { base with clock := TcpLayerTopTimersChosen.effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := TcpLayerTopTimersChosen.effNow base now }
      net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem
      { base with clock := TcpLayerTopTimersChosen.effNow base now } at_
      (TcpLayerTopTimersChosen.effNow base now) = ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTopTimersTickTake.raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTopTimersTickTake.raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := TcpLayerTopDataArriveDueKeep.take_general_retake mem laws base after1
    net bytes sy ce now (TcpLayerTopTimersChosen.effNow base now) hdecode hseg hign_seg hclk0 hfind0
    htick0 hclk1 hmut1 open1 hfixed hrep hadv rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok
    rel1.clock_inv.owed_len_le rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ :=
    TcpLayerTopDataArriveDueKeep.keep_finish (L0 := l) htake0 obs relA at1 on1 atP onP atA onA
      heffT ((TcpLayerTopDataArriveDueKeep.clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- Specializes `TcpLayerTopDataArriveQuiet.DataQuietGoInputs` to
`TcpLayerTopDataCloseDueCompose.OpenDataGoInputs`, deriving
`CrossingAckCompatible` from `hsettled` when `c.send.una = c.send.iss` and from
`established` (`RowMatchesInc.agreed_sync`) when `c.send.iss.val < c.send.una.val`. -/
theorem openDataGoInputs_of_dataQuietGoInputs
    (inputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs) :
    TcpLayerTopDataCloseDueCompose.OpenDataGoInputs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0
    net bts arv m sg bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env _ hnow hrecv hdec hsg hbts hrep hdisc _
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin _ hingress hact hgo hrun hclk
    howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hce : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed c decoded sg arv.ce then arv.ce else false) = true →
      arv.ce = true := by
    intro h0
    split at h0
    · exact h0
    · cases h0
  obtain ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hrq, hsamp, hsettled,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hft : HasFourTuple c.state :=
    TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent :=
    (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hst).2.2.2.2
  have hset : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hiu | hge
    · have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hmatch0.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hsynA]; rfl
      exact (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL
    · exact hsettled (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
        (arv.ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) q samp) := by
    intro hcross hunset _
    rw [hset hcross] at hunset
    cases hunset
  exact ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hrq, hsamp, hcompat,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok⟩

/-- Due open-data arrival discharge combining
`TcpLayerTopDataCloseDueCompose.dataDue_of_quiet_and_open_go` (eliminating
`dataStillDue`), `openDataGoInputs_of_dataQuietGoInputs`,
`TcpLayerTopDataArriveQuiet.dataQuietEst_live` / `dataQuietOther_live` (`996ca4cb86`),
and `TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (`fb4059ea3c`). -/
theorem dataDue_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow s now).val ∧
        row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataCloseDueCompose.dataDue_of_quiet_and_open_go total challengeCountOk
    (openDataGoInputs_of_dataQuietGoInputs dataQuietGoInputs)
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))
    timerTickRecordInputs timerTickDeferredReceipt dataDeferredControl
    (fun now b rel proto dg src dst net bytes sy ce base effective at_ row
      hb ha hn hd hsy hce unicast hroute relP clockP targets1 hs hnotdue =>
      TcpLayerTopDataArriveQuiet.dataQuietEst_live challengeCountOk dataQuietGoInputs
        now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd unicast hsy hce hroute relP clockP targets1 hs hnotdue)
    (fun now b rel proto dg src dst net bytes sy ce base effective at_ row
      hb ha hn hd hsy hce unicast hroute relP clockP targets1 hs hnotdue =>
      TcpLayerTopDataArriveQuiet.dataQuietOther_live challengeCountOk dataQuietGoInputs
        (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))
        now b rel proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd unicast hsy hce hroute relP clockP targets1 hs hnotdue)

/-- Assemble `TcpLayerTopPhases.DataArrive` via
`TcpLayerTopDataArriveQuiet.dataArrive_of_due_and_go`, `dataDue_live`
(eliminating `dataStillDue`), and
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (
eliminating `dataQuietEst`, `dataQuietOther`, and `unaIssCrossingOffers`). -/
theorem dataArrive_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs) :
    DataArrive mem laws config key :=
  TcpLayerTopDataArriveQuiet.dataArrive_of_due_and_go
    (dataDue_live total timerTickRecordInputs timerTickDeferredReceipt dataDeferredControl
      challengeCountOk dataQuietGoInputs)
    challengeCountOk dataQuietGoInputs
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))

section DataQuietRowReads

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts runSack runSackLen CloseRun)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopCloseArriveTotal (SyncState arrive_open_general_with_sync_total_spec)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvEndNextDefs (SlotWf slotWf_of_rowsInv)
open TcpLayerTopTimersChosen (effNow effNow_val)
open TcpLayerTopDataArriveQuiet
  (DataQuietGoStep DataQuietGoInputs dataQuietGoStep_of_inputs
   fin_bit_u8_false_of_nat flags_fin_false_of_u8 arrivalClock_eq_effNow
   effNow_route_eq una_ne_iss_of_not_finWait1
   arrive_open_with_open_data_reduce_and_total)

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

private theorem open_data_state6 {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
      st = .CloseWait ∨ st = .Closing ∨ st = .LastAck := by
  cases st with
  | Established => exact Or.inl rfl
  | FinWait1 => exact Or.inr (Or.inl rfl)
  | FinWait2 => exact Or.inr (Or.inr (Or.inl rfl))
  | CloseWait => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait => cases h

/-- `TcpLayerTopDataArriveQuiet.dataQuiet_open_step` discharging challenge-ACK counts
from `RowReads` on the four-tuple open-data row. -/
theorem dataQuiet_open_step_of_rowReads
    {s base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now effective : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (_rel0 : TcpTopRel mem laws config key s l h)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (unicast : DestinationUnicast b)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (rel : TcpTopRel mem laws config key base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (hclk : (tcpHostForm config.receive_bytes key).clock
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
      effective = (tcpHostForm config.receive_bytes key).clock l now)
    (target : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (notDue : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val))
    (go : DataQuietGoStep)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row' : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row'.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row' inc →
      TcpLayerTopRowReads.RowReads row' inc) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
    ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
      TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  let r := tcpHostForm config.receive_bytes key
  let t : Nat := r.clock l now
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  let L0 : List (CallsEv Msg) := l ++ prelude
  let now1 : U64 := arrivalClock base effective
  have hnow1_eff : now1 = effNow base effective := arrivalClock_eq_effNow base effective
  have quiet : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := by
    rw [hnow1_eff]; exact notDue
  have hnow1_eq : now1.val = max effective.val base.clock.val := arrivalClock_val base effective
  have hnow1_t : now1.val = t := by
    rw [hnow1_eq, rel.clock_inv.clock_eq]
    exact hclk
  obtain ⟨proto', dg', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec,
    hsy', hign, hfind, hslot, hfin_eq⟩ := target
  have hdg_eq : dg' = dg := by
    have heq := hb'.symm.trans hb
    cases heq
    rfl
  rw [hdg_eq] at ha' hd' hsy'
  have hsrcdst := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
  rw [hsrcdst.1, hsrcdst.2] at hn'
  have hnet_eq : net' = net := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
  have hbytes_eq : bytes' = bytes := Result.ok_injective (hd'.symm.trans hd)
  have hsy_eq : sy' = sy := Result.ok_injective (hsy'.symm.trans hsy)
  rw [hnet_eq, hbytes_eq] at hdec
  rw [hsy_eq, hnet_eq] at hign
  rw [hnet_eq] at hfind
  have hce_dg : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit ha hn
  have hce_eq : ce = dgCeBit dg := Result.ok_injective (hce.symm.trans hce_dg)
  subst hce_eq
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_fit, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hseg_fl]
    exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false :=
    flags_fin_false_of_u8 sg.flags hfin_u8
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  obtain ⟨relC0, atC0, onC0⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core effective []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
  have hs1_eq : s1 = (if effective > base.clock then { base with clock := effective } else base) := by
    dsimp only [s1, now1, arrivalClock]
    split <;> rfl
  let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
  have rel1 : TcpTopRel mem laws config key s1 L h := by
    rw [hs1_eq]
    simpa only [L, L0, List.append_nil, hclk] using relC0
  have atC : r.At t [.clockTick t] := by
    simpa only [List.append_nil, hclk] using atC0
  have onC : OnTime r L0 [.clockTick t] t t := by
    simpa only [List.append_nil, hclk] using onC0
  have hL : r.clock L now1 = t := by
    have hlat_le : r.latest L0 ≤ t := by
      rw [← rel.clock_inv.clock_eq, ← hnow1_t, hnow1_eq]
      exact Nat.le_max_right _ _
    have latestClock : r.latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at hlat_le rfl
    change max now1.val (r.latest L) = t
    rw [hnow1_t, latestClock, Nat.max_self]
  have hle : row.now.val ≤ now1.val := by
    have h0 := rel.clock_inv.row_now_le at_ row hslot
    omega
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 at_ row := hslot
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows at_
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows at_ row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) at_ = _
        rw [eread]; simp⟩
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b at_ row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  obtain ⟨csBase, -, -, hNbBase, -⟩ := rel.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf at_ row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId at_ row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId at_ row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row0.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
    decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;>
      first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [ha] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hn] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb ha hn, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 base.key decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port (dgCeBit dg) now1 ends htick
    (open_data_open_with_state openRow) hends
  have hwf1b := slotWf_of_rowsInv hRows hslot1b
  have hsound1b := hRows.cold_mask_sound _ _ hslot1b
  have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot1b
  obtain ⟨final, hopen_with, hrun⟩ :=
    arrive_open_with_open_data_reduce_and_total row decoded sg bytes ends (dgCeBit dg) now1
      openRow hwf1b hsound1b env hsyn_est (by omega) (by omega)
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (.None, final) := by
    rw [hrow]; exact hopen_with
  have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
    unfold Tcp.step_clock
    dsimp only [now1, arrivalClock]
    split <;> rfl
  have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
      rfl (fun _ => rfl) _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNbBase.time_wait_only at_ row hslot (open_data_state_ne openRow).2.1).2]
    exact fun h0 => Bool.false_ne_true h0.2
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws)
    env now1.val (tcpOcts bytes.val) arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = r.clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked_closed mem laws
      base net bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf at_ row0 hslot1b
    have hnr : row0.reset = conn.Reset.None :=
      hRows.live_no_reset at_ row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb_read
      ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv at_ row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId at_ row0) t .aborted
    refine ⟨at_, afterR, [.clockTick t] ++ [ev1, ev2], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base net
      bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep_owed : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep_owed hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨at_, afterN, [.clockTick t] ++ [evN], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b hsound1b hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows at_
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows at_ row0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = r.clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hce' hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb_read hout
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base
      net bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
    let after : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId at_ row0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
        samp) m :: rest
    have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨at_, after, [.clockTick t] ++ es, htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using relA)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at atS
        exact atS event inStep at' time
    · intro recover
      rw [hL] at onS
      simpa only [L, L0, prelude, List.append_assoc] using onS (onC recover)

/-- `TcpLayerTopDataCloseDueCompose.dataStillDue_of_open_go`  discharging
challenge-ACK counts from `RowReads`  and `CrossingOffers` from
`RowMatchesInc.crossing_offers`. -/
theorem dataStillDue_of_rowReads_live
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (openDataGoInputs : TcpLayerTopDataCloseDueCompose.OpenDataGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      DestinationUnicast b →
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
        base.clock.val ≤ effective.val →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro s l h now b _ unicast proto dg src dst net bytes sy ce base effective at_ row
    r t prelude hb_eq haddr hnet hbytes hsy hce hclk_le relP clockP targets openRow hfixed hper
  let L1 : List (CallsEv Msg) := l ++ prelude
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := relP.witness
  have h4t : HasFourTuple row.state := TcpLayerTopDataArriveDueKeep.open_four openRow
  obtain ⟨p', d', a', z', n', bs', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign, hfind, hslot,
    hfin_eq⟩ := targets
  rw [hb_eq] at hb'; injection hb' with hu; injection hu with _ hdg; subst hdg
  rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
  rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
  rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
  rw [hsy] at hsy'; obtain rfl := Result.ok_injective hsy'
  have hwake_eq := hNb.timers_wake_eq at_ row hslot
  have hdue : row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val := by
    have : row.timers.wake.val ≤ row.timers.persist.val := by rw [hwake_eq]; omega
    omega
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hns : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (TcpLayerTopDataArriveDueKeep.open_ne openRow).2.2.1
  have htc : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective = ok row := by
    unfold TcpLayerTopTimersTickTake.TickRun at hfixed
    simp only [show ((row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effective = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte] at hfixed
    exact hfixed
  obtain ⟨cT, htc', -, -, -, -, -, -, -, -, -, -, hnow_cT, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective hns hwf.2.1 hwf.1 a26.1 a17 a18
  have hcT_eq : cT = row := TcpLayerArrive.ok_inj (htc'.symm.trans htc)
  subst cT
  have hrow_le_eff : row.now.val ≤ effective.val :=
    Nat.le_trans (relP.clock_inv.row_now_le at_ row hslot) hclk_le
  have hnow_eq : row.now = effective := by
    apply UScalar.eq_of_val_eq
    have hstep_v : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).now.val
        = effective.val := by
      show (if effective > row.now then effective else row.now).val = effective.val
      by_cases hgt : effective > row.now
      · simp only [hgt, ↓reduceIte]
      · have hnotlt : ¬ (row.now.val < effective.val) := hgt
        simp only [hgt, ↓reduceIte]; omega
    rw [hnow_cT, hstep_v]; exact Nat.max_self _
  have htw : row.incarnation.tw_at_far = false :=
    (hNb.time_wait_only at_ row hslot (TcpLayerTopDataArriveDueKeep.open_ne openRow).2.1).2
  have hrowTick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective = ok row :=
    TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed _ _ _ _ row effective hnow_eq htw hfixed
  have heff_t : effective.val = t := by
    rw [← clockP]
    unfold Machines.Rfc.clock
    rw [← relP.clock_inv.clock_eq]
    omega
  have hnow0 : row.now.val = r.clock L1 effective := by rw [clockP, hnow_eq, heff_t]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId at_ row) = init ++ [inc] := by
    cases h0 : cs (slotRecordId at_ row) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto :=
    hmatch.crossing_offers h4t
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
    decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl, hseg_fl]
    have h1 := TcpLayerArrive.has_fin decoded.fields.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    have h0 : ((decoded.fields.flags &&& arrive.FIN) != 0#u8) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hne : (decoded.fields.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp ht
      have hv : (decoded.fields.flags.val &&& arrive.FIN.val) = 0 := by
        have hf := hfin_eq.symm
        simp only [bne_eq_false_iff_eq] at hf
        exact hf
      apply hne; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact hv
    rw [h0] at h1
    exact (Result.ok_injective h1).symm
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨final, hopen_with, hrun⟩ :=
    TcpLayerTopDataCloseDueCompose.arrive_open_with_sync_total_general row decoded sg bytes
      ends (dgCeBit dg) effective openRow hwf (hRows.cold_mask_sound _ _ hslot) env
      (TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot) (by omega) (by omega)
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row base.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) effective ends hrowTick (open_data_open_with_state openRow) hends
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) effective =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr]; exact hopen_with
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env effective.val
    (tcpOcts bytes.val) arv hsr (congrArg UScalar.val hnow_eq).symm hrecv hdisc hce' hrun
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [relP.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hrep_base : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases hro : base.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [relP.host_queue.reports_owed_sound hro at_ row hslot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg bytes _ _ _ _ final hrun hrst'
    have hns' : row.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg.seq hns' env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopDataCloseDueCompose.take_general_open_fixed_closed mem laws base net bytes sy
        (dgCeBit dg) effective hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row effective.val (tcpOcts bytes.val) arv .reset
      false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L1 _ row inc h4t hmatch).challenge_sync h4t).2 config.receive_bytes key)
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow_eq] at hchallenge
    have hwf' := hRows.slot_wf at_ row hslot
    have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := effective) (b := b) (rep := .aborted) (crep := .Aborted)
      relP hR hRows hNb hDue hslot h4t (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl
      (by show effective.val = r.clock L1 effective; exact (congrArg UScalar.val hnow_eq).symm.trans hnow0) hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => relP.host_queue.advice_owed_sound hadv at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf'.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf'.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf'.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change row.now.val ≤ effective.val; rw [hnow_eq])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [clockP] at hR1 hAt hOT
    exact ⟨at_, afterR, _, htake, hR1, hAt, hOT⟩
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopDataCloseDueCompose.take_general_open_fixed_row mem laws base net bytes sy
        (dgCeBit dg) effective hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr
        ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row effective.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L1 _ row inc h4t hmatch).challenge_sync h4t).2 config.receive_bytes key)
      (fun ht => (hthrottle ht).2.2)
    rw [hnow_eq] at hchallenge
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : row.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t).2.2.2.1
    have hrepN : ((TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      rw [hrep_base, hrep_base]
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := effective) (b := b)
      relP hR hRows hNb hDue hslot h4t (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      (by show effective.val = r.clock L1 effective; exact (congrArg UScalar.val hnow_eq).symm.trans hnow0) hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrepN hadvice rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change row.now.val ≤ effective.val; rw [hnow_eq])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [clockP] at hAt hOT
    exact ⟨at_, afterN, _, htake, hR1, hAt, hOT⟩
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row) openRow hwf (hRows.cold_mask_sound _ _ hslot)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 base.rows at_
    have hslot0 := hslot
    obtain ⟨-, -, -, hr0⟩ := hslot0
    rw [hr0] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 base.rows at_ row back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hrep' : s'.reports_owed = (base.reports_owed || row.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hclk' : s'.clock.val = r.clock L1 effective := by rw [clockP]; exact heff_t
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    let go : TcpLayerTopDataCloseDueCompose.OpenDataGoStep :=
      TcpLayerTopDataCloseDueCompose.openDataGoStep_of_inputs openDataGoInputs
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      go (m := m) relP hR hRows hNb hDue hslot
        openRow hcs_eq hmatch env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out relP hR
      hRows hNb hDue hslot h4t hcs_eq hmatch hb hout
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopDataCloseDueCompose.take_general_open_fixed_row mem laws base net bytes sy
        (dgCeBit dg) effective hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr
        ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := procEv (slotRecordId at_ row) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [clockP] at atS' onS'
    exact ⟨at_, afterP, esP, htake, relA, atS', onS'⟩

/-- Due open-data arrival discharge from `RowReads`  and
`RowMatchesInc.crossing_offers`, eliminating `challengeCountOk`,
`unaIssCrossingOffers`, and `dataStillDue`. -/
theorem dataDue_of_rowReads_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow s now).val ∧
        row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataArriveDueClose.dataDue_of_arms total timerTickRecordInputs
    timerTickDeferredReceipt dataDeferredControl
    (data_kept_arm_live
      (fun now b rel unicast proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce _ relP clockP targets1 hs hnotdue => by
        have hopen : IsOpenDataState row.state := by simp [IsOpenDataState, hs]
        exact dataQuiet_open_step_of_rowReads now effective b proto dg src dst net bytes sy ce
          at_ row rel hb ha hn hd unicast hsy hce relP clockP targets1 hopen hnotdue
          (dataQuietGoStep_of_inputs dataQuietGoInputs) rowReads)
      (fun now b rel unicast proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce _ relP clockP targets1 hs hnotdue => by
        have hopen : IsOpenDataState row.state := by
          rcases hs with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
        exact dataQuiet_open_step_of_rowReads now effective b proto dg src dst net bytes sy ce
          at_ row rel hb ha hn hd unicast hsy hce relP clockP targets1 hopen hnotdue
          (dataQuietGoStep_of_inputs dataQuietGoInputs) rowReads)
      (dataStillDue_of_rowReads_live rowReads
        (openDataGoInputs_of_dataQuietGoInputs dataQuietGoInputs)))

/-- Assemble `TcpLayerTopPhases.DataArrive` from `RowReads`  and
`RowMatchesInc.crossing_offers`, eliminating `dataQuietEst`,
`dataQuietOther`, `unaIssCrossingOffers`, `challengeCountOk`, and `dataStillDue`
. -/
theorem dataArrive_of_rowReads_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs) :
    DataArrive mem laws config key := by
  intro s l h now b rel phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  by_cases hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDue_of_rowReads_live total timerTickRecordInputs timerTickDeferredReceipt
      dataDeferredControl rowReads dataQuietGoInputs now b rel at_ row htarg hopen hdue
  · refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel htarg ?_
    intro proto dg src dst net bytes sy ce base effective _ _ _ hb ha hn hd unicast
      hsy hce hroute hrel hclk htarg'
    have huni : DestinationUnicast b := by
      intro p' dg' s' d' n' hb' ha' hn'
      have hdg : dg' = dg := by
        have heq := hb'.symm.trans hb
        cases heq
        rfl
      subst hdg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
      obtain rfl := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
      exact unicast
    have hnotDueB : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧
        row.timers.wake.val < seq.FAR.val) := by
      rw [effNow_route_eq mem s base now effective ce hroute]
      exact hdue
    exact dataQuiet_open_step_of_rowReads now effective b proto dg src dst net bytes sy ce
      at_ row rel hb ha hn hd huni hsy hce hrel hclk htarg' hopen hnotDueB
      (dataQuietGoStep_of_inputs dataQuietGoInputs) rowReads

end DataQuietRowReads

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

/-- Direct checked export of `TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed`
(`abd0126810`: quiet `LastAck` FIN-ACKed arrival with `FinAckedLog` discharged internally). -/
theorem lastAck_fin_acked_closed_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
      row.timers.wake < seq.FAR))
    (acked : ∀ dg src dst net bytes decoded sg,
      TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
      TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row decoded sg bytes
        (TcpLayerTopCloseArriveCommon.dgCeBit dg)
        (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now)) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed now b rel selected state quiet acked

/-- Due `Closing` arrival discharge combining
`TcpLayerTopCloseArriveClosingDueClose.arrive_closing_due_closed` (`763008b35d`),
`TcpLayerTopCloseArriveClosingDueSurvive.closingDueSurvive_live` (`5d6da60fdd`), and
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (`fb4059ea3c`). -/
theorem closingDue_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row
          (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel phase i row hasFin sel hcl hdue
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  by_cases hcloses :
      TcpLayerTopCloseArriveClosingDueClose.ClosingTickCloses row
        (TcpLayerTopTimersChosen.effNow s now)
  · have hretry : TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row
          (TcpLayerTopTimersChosen.effNow s now) := by
      intro hhit
      obtain ⟨_, reads, _, _, _⟩ := rel.witness
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
      exact ((timerTickRecordInputs now rel reads hslot).2.1 hhit).2 l
    exact TcpLayerTopCloseArriveClosingDueClose.arrive_closing_due_closed rel total hoffer
      sel (.inl hcl) hcloses hretry timerTickDeferredReceipt
      (closingDueDeferredControl now b rel i row hasFin sel hcl)
  · exact TcpLayerTopCloseArriveClosingDueSurvive.closingDueSurvive_live challengeCountOk
      closeGoInputs
      (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))
      timerTickRecordInputs timerTickDeferredReceipt
      now b rel phase i row hasFin sel hcl hdue hcloses

/-- Due `LastAck` arrival discharge via `TcpLayerTopDataCloseDueCompose.lastAckDue_closed`
(eliminating `lastAckFinAckedLog`). -/
theorem lastAckDue_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataCloseDueCompose.lastAckDue_closed total challengeCountOk closeGoInputs
    timerTickRecordInputs timerTickDeferredReceipt

/-- Due open-data peer-`<FIN>` arrival discharge via
`TcpLayerTopDataCloseDueCompose.peerFinDue_of_inputs` (eliminating
`peerFinKept`) and `TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live`
. -/
theorem peerFinDue_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b :=
  TcpLayerTopDataCloseDueCompose.peerFinDue_of_inputs total challengeCountOk peerFinGoInputs
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))
    timerTickRecordInputs timerTickDeferredReceipt peerFinDeferredControl

/-- Assemble `TcpLayerTopPhases.CloseInputs` from `TcpLayerTopCloseArrivalInputs.close_inputs`,
`TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener`, `RowMatchesInc.settings_reads`,
`RowMatchesInc.tw_retransmit_clear`, `TcpLayerTopCloseTwStay.time_wait_stay`,
`TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room` (`e226644ec2`),
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (`fb4059ea3c`),
`TcpLayerTopCloseArriveClosingArms.close_arrival_quiet`,
`TcpLayerTopDataCloseDueCompose.lastAck_arrival_quiet_closed` (eliminating
`lastAckFinAckedLog`),
`closingDue_live`, `lastAckDue_live`,
`TcpLayerTopCloseArrivePeerFin.peerFin_arrival` (with `closeCrossingSynAck` discharged via
`TcpProtoSpec.crossingSynAck_false_of_synchronized`), and `peerFinDue_live` (
eliminating `peerFinKept`). -/
theorem closeInputs_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    -- Two `TimeWait` row facts for `time_wait_stay` (discharged on `TcpTopInvPlus` by
    -- `twRowFacts_of_tcpTopInvPlus`).
    (twRowFacts : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (b : Bl),
      TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b)
    -- Phase 2/3 shared Go-step inputs (Codex receive + adv):
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    -- Shared Phase 4 tick inputs used by `closingDue_live`, `lastAckDue_live`, and `peerFinDue_live`:
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row
          (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    -- Due timer branch of a `peerFin` arrival :
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key) :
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
      time_wait_no_room := TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room now b rel phase
      closing := fun i row hasFin sel hcl => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b rel sel (.inl hcl) hquiet
            (closeGoStep_of_inputs_live closeGoInputs)
            (fun hu L nm inc hm =>
              TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live
                (mem := mem) (laws := laws) now row L nm inc (.inl hcl) hu hm)
            (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              challengeCountOk L nm
                { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
            (fun hla => absurd (hcl.symm.trans hla) (by intro h0; cases h0))
        · exact closingDue_live total challengeCountOk closeGoInputs
            timerTickRecordInputs timerTickDeferredReceipt closingDueDeferredControl
            now b rel phase i row hasFin sel hcl (Classical.not_not.mp hquiet)
      last_ack := fun i row hasFin sel hla => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · exact TcpLayerTopDataCloseDueCompose.lastAck_arrival_quiet_closed challengeCountOk
            closeGoInputs now b rel sel hla hquiet
        · exact lastAckDue_live total challengeCountOk closeGoInputs timerTickRecordInputs
            timerTickDeferredReceipt now b rel phase i row hasFin sel hla
            (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b rel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun _ _ _ _ hm =>
            hm.crossing_offers (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen))
          (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
            challengeCountOk L nm
              { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
          (fun hdue => peerFinDue_live total challengeCountOk peerFinGoInputs
            timerTickRecordInputs timerTickDeferredReceipt peerFinDeferredControl
            now b rel phase i row sel hopen hdue) }

/-- Due `Closing` arrival discharge from `RowReads` (`3a4e8e69d5`) and
`RowMatchesInc.crossing_offers` (`fb4059ea3c`), eliminating `challengeCountOk` and
`unaIssCrossingOffers`. -/
theorem closingDue_of_rowReads_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row
          (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hcl hdue
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  by_cases hcloses :
      TcpLayerTopCloseArriveClosingDueClose.ClosingTickCloses row
        (TcpLayerTopTimersChosen.effNow s now)
  · have hretry : TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row
          (TcpLayerTopTimersChosen.effNow s now) := by
      intro hhit
      obtain ⟨_, reads, _, _, _⟩ := rel.witness
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
      exact ((timerTickRecordInputs now rel reads hslot).2.1 hhit).2 l
    exact TcpLayerTopCloseArriveClosingDueClose.arrive_closing_due_closed rel total hoffer
      sel (.inl hcl) hcloses hretry timerTickDeferredReceipt
      (closingDueDeferredControl now b rel i row hasFin sel hcl)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have hkept :=
      TcpLayerTopCloseArriveClosingDueSurvive.closingDue_kept rel hslot (.inl hcl) hcloses
    exact TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due_full now b rel sel (.inl hcl)
      hdue
      (TcpLayerTopCloseArriveClosingDueSurvive.closingDue_tickOut
        timerTickRecordInputs timerTickDeferredReceipt hdue)
      hkept
      (closeGoStep_of_inputs_live closeGoInputs)
      (fun _ row1 hrun1 _ _ _ _ hm1 =>
        have four1 : HasFourTuple row1.state := by rw [hkept row1 hrun1, hcl]; trivial
        hm1.crossing_offers four1)
      (fun row1 hrun1 L nm inc hm1 =>
        have four1 : HasFourTuple row1.state := by rw [hkept row1 hrun1, hcl]; trivial
        ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
          ((rowReads L nm row1 inc four1 hm1).challenge_sync four1).2 config.receive_bytes key⟩)
      (fun hla => absurd (hcl.symm.trans hla) conn.State.noConfusion)

/-- Due `LastAck` arrival discharge from `RowReads`  and
`TcpLayerTopDataCloseDueCompose.lastAck_fin_acked_due_closed`,
eliminating both `challengeCountOk` and `lastAckFinAckedLog`. -/
theorem lastAckDue_of_rowReads_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hla hdue
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  by_cases hcloses :
      TcpLayerTopCloseArriveClosingDueClose.ClosingTickCloses row
        (TcpLayerTopTimersChosen.effNow s now)
  · have hretry : TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row
          (TcpLayerTopTimersChosen.effNow s now) := by
      intro hhit
      obtain ⟨_, reads, _, _, _⟩ := rel.witness
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
      exact ((timerTickRecordInputs now rel reads hslot).2.1 hhit).2 l
    exact TcpLayerTopCloseArriveClosingDueClose.arrive_lastAck_due_closed rel total hoffer
      sel hla hcloses hretry
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have hkept :=
      TcpLayerTopCloseArriveClosingDueSurvive.closingDue_kept rel hslot (.inr hla) hcloses
    have htickOut :=
      TcpLayerTopCloseArriveClosingDueSurvive.closingDue_tickOut (s := s) (h := h) (i := i)
        timerTickRecordInputs timerTickDeferredReceipt hdue
    exact TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due now b rel sel (.inr hla)
      hdue htickOut hkept
      (closeGoStep_of_inputs_live closeGoInputs)
      (fun hcl => absurd (hla.symm.trans hcl) conn.State.noConfusion)
      (fun row1 hrun1 L nm inc hm1 =>
        have four1 : HasFourTuple row1.state := by rw [hkept row1 hrun1, hla]; trivial
        ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
          ((rowReads L nm row1 inc four1 hm1).challenge_sync four1).2 config.receive_bytes key⟩)
      (fun _ row1 hrun1 hfinAcked =>
        TcpLayerTopDataCloseDueCompose.lastAck_fin_acked_due_closed now b rel sel hla hdue
          htickOut hkept row1 hrun1 hfinAcked)

section CloseRowReads

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open TcpLayerTopTimersChosen
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms hiding arrivalClock_val
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveClosingDueSurvive hiding ClosingTickCloses
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep

/-- Quiet `LAST-ACK` arrival discharge from `RowReads`  and
`TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed`,
eliminating both `challengeCountOk` and `lastAckFinAckedLog`. -/
theorem lastAck_arrival_quiet_of_rowReads_live
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel i row hasFin selected hla quiet
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hla
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [hla]; trivial
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock; rw [latestClock]; omega
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow; obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b i row0 := ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg (close_state_ne state).2.1)
    (Or.inl (close_state_ne state).2.2.1)
    (by change row.state ≠ .SynReceived; rw [hla]; exact conn.State.noConfusion)
  dsimp only at hroute
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]; rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (close_state_ne state).2.1).2]
    exact fun h => Bool.false_ne_true h.2
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨reply, final, hrun⟩ := close_returns now b rel selected state dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := by
      show row.state ≠ _; rw [hla]; exact conn.State.noConfusion
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      state hclk1 hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (close_state_ne state).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg := .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ state hclk1
      hle quiet htw harr ⟨(close_state_ne state).1, (close_state_ne state).2.2.2⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : row0.state ≠ .SynSent := by rw [show row0.state = .LastAck from hla]; exact conn.State.noConfusion
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt; exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      rw [hup.at_row] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { s1b with
        rows := back' (some final)
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hrep' : s'.reports_owed =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
          (s.reports_owed || row.reports.pending || final.reports.pending)
        cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
        rw [hL]; exact hnow1_t
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      let go : CloseGoStep := TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
        go (m := m) rel1b hR hRows hNb hDue hslot1b state hcs_eq hmatch env hnow0 hrecv hdec hseg
          rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm hloc_port hrem_port
          (fun hr => absurd hr (by simp [arv, dgArrival]))
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
          hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadvice rfl rfl ecount' hother' hat'
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1
        net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
        state hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
      let after : Tcp M Bf Rn Rw Ow := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hobs' : TcpObsEq mem after s' := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hcount, ecount', ecount]
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj, hup.other j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
        rest
      have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inClock | inStep
        · exact atC event inClock at' time
        · rw [hL] at atS; exact atS event inStep at' time
      · intro recover
        rw [hL] at onS
        simpa only [L, List.append_assoc] using onS (onC recover)
    · have hU2 : row0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : row0.send.max.val - row0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) row0 sg (runSack row decoded sg (dgCeBit dg))
          (runSackLen row decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'; obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, after⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match row0.send.fin with
        | .Sent at' => decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
        | _ => false) = true
      · have hclosed := (after.2 finished).2.2.1 hla
        have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
        have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
        have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hflags.1
        have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hflags.2.1
        have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hflags.2.2
        obtain ⟨hmiss, hpass⟩ := lastAck_closed_run_checks
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row0 sg bytes _ _ _ reply final hla hrun hrst_f hfinal_st env.next_lim htext
        have hfin_at : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
            at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val) := by
          have hfa : (match row.send.fin with
              | .Sent at' =>
                decide ((if row.send.una.val < ack.val then ack.val else row.send.una.val) > at'.val)
              | _ => false) = true := finished
          cases hf : row.send.fin with
          | Sent at' => rw [hf] at hfa; exact ⟨at', rfl, of_decide_eq_true hfa⟩
          | None => rw [hf] at hfa; simp at hfa
          | Queued => rw [hf] at hfa; simp at hfa
        refine TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed now b rel selected hla quiet ?_
        intro dg' src' dst' net' bytes' decoded' sg' harr'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decodedArrival_unique harrival harr'
        exact ⟨hrst_f, hmiss, hpass, hsyn_f, hack_f, ack, reply, final, hlift, ⟨hlo, hhi⟩, hfin_at,
          hrun⟩
      · exact absurd (after.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

/-- `TcpLayerTopDataCloseDueCompose.peerFinKept_of_inputs`  discharging
challenge-ACK counts from `RowReads`  and `CrossingOffers` from
`RowMatchesInc.crossing_offers`. -/
theorem peerFinKept_of_rowReads_live
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs) :
    TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem laws config key := by
  intro s l h now b i row net bytes sy ce rows after1 cT0 events cs1
    rel selected openRow unicast relS observed targetS publicRun
    hstep htick frame curSlot curState rel1 reads1 rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign,
    hfind, hslot, hce⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  let now1 : U64 := effNow start now
  have hstepped : stepped start now = { start with clock := now1 } := by
    unfold stepped now1 effNow; split_ifs <;> rfl
  have hclk0 : Tcp.step_clock mem start now = ok (now1, { start with clock := now1 }) := by
    rw [hstep, hstepped]
  have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } i now1 = ok (false, after1) := by
    rw [← hstepped]; exact htick
  have hfind0 : Tcp.find_for mem { start with clock := now1 } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ hfind
  have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
  have hnow1_t : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    show (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now
    rw [effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4tA
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max now.val start.clock.val := effNow_val start now
    omega
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot (open_ne openRow).2.1).2
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false := fun r' => by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact openRow
  have h4t1 : HasFourTuple cT0.state := open_four hopen1
  have htw1 : cT0.incarnation.tw_at_far = false :=
    (nb1.time_wait_only i cT0 curSlot (open_ne hopen1).2.1).2
  have ⟨hnow1, hends1, hrowTick1⟩ :
      cT0.now = now1 ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 := by
    by_cases hdue : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
    · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
            hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
            curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA openRow hstepA hwakeA hdue htc curState
      have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT,
        TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed _ _ _ _ cT now1 hnow1' htw1 hfixed⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨-, h0⟩)
          · exact hdue h0
          · rw [htwA] at h0; cases h0
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      rw [hbl_row rowNow] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some rowNow)) i = ok (some rowNow)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
      have hnow_eq : rowNow.now = now1 := by
        show (if now1 > row.now then now1 else row.now) = now1
        by_cases hgt : now1 > row.now
        · simp only [hgt, ↓reduceIte]
        · have hnotlt : ¬ (row.now.val < now1.val) := hgt
          simp only [hgt, ↓reduceIte]
          exact UScalar.eq_of_val_eq (by omega)
      have hng : ¬ (now1 > rowNow.now) := by rw [hnow_eq]; exact Nat.lt_irrefl _
      have hcond : ((rowNow.incarnation.timers.wake <= now1) &&
          (rowNow.incarnation.timers.wake < seq.FAR)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        exact hdue ⟨h0.1, h0.2⟩
      refine ⟨hnow_eq, rfl, ?_⟩
      unfold TcpLayerTopDataGeneralRowWith.rowTick
      dsimp only
      rw [hcond]
      simp [hng]
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = now1.val :=
    clock_of_rel rel1 hclk1
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (rows1.slot_wf i cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs1 (slotRecordId i cT0) = init ++ [inc] := by
    cases h0 : cs1 (slotRecordId i cT0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := cT0.state) hopen1
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t1
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot rows1 curSlot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers rows1 reads1 curSlot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4tA
  rw [← hends1] at hdp_eq hsp_eq hnet_m
  have hnet_m_sym : NetMatches net cT0.ends.network := by
    cases h1 : net <;> cases h2 : cT0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair cT0.ends = inc.pair := hmatch.pair_eq h4t1
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hfin_eq : ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) = true := by
    obtain ⟨p', d', a', z', n', bs', dec', sy', hb', ha', hn', hd', hdec', _, _, _, _, hf'⟩ := targetS
    rw [hb_eq] at hb'; cases hb'
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
    rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
    rw [hdec] at hdec'
    have hdd := Result.ok_injective hdec'
    injection hdd with hdd; subst hdd
    exact hf'.symm
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]; exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true; rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed cT0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) cT0 sg bytes
    (runSack cT0 decoded sg (dgCeBit dg)) (runSackLen cT0 decoded sg (dgCeBit dg))
    (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    (open_data_sync_state hopen1) hwf1 (rows1.cold_mask_sound _ _ curSlot) (by omega) (by omega)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends hrowTick1 (open_data_open_with_state hopen1) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (open_data_state_ne hopen1).2.1)
    (Or.inr hfin_u8)
    (open_data_state_ne hopen1).2.2.2.1
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hce' hrun
  have finish : ∀ (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      TcpTopRel mem laws config key afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes key).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes key) L1 es' now1.val now1.val →
      ArriveObl mem laws config key s l h now b := by
    intro afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ htake, trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        TcpTopRel mem laws config key afterF (l ++ (events ++ es')) (h ++ [.below b]))
    · intro ev hev te hte
      rcases List.mem_append.mp hev with hm | hm
      · exact (at1 ev hm te hte).trans hnow1_t
      · exact (hatF ev hm te hte).trans hnow1_t
    · intro hrec
      rw [← hnow1_t] at hrec ⊢
      simpa only [L1, List.append_assoc] using honF (on1 hrec)
  have hrep_after : (cT0.reports.pending || after1.reports_owed) = after1.reports_owed := by
    cases hro : after1.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [rel1.host_queue.reports_owed_sound hro i cT0 curSlot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg bytes _ _ _ _ final hrun hrst'
    have hns : cT0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne hopen1).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = cT0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt cT0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = cT0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec cT0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_closed mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx cT0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L1 _ cT0 inc h4t1 hmatch).challenge_sync h4t1).2 config.receive_bytes key)
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow1] at hchallenge
    have hwf := rows1.slot_wf i cT0 curSlot
    have hnr : cT0.reset = conn.Reset.None := rows1.live_no_reset i cT0 curSlot (open_data_state_ne hopen1).1
    let afterR : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := true || after1.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes cT0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1.host_queue.advice_owed_sound hadv i cT0 curSlot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    exact finish afterR _ htake hR1 hAt hOT
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr
        ⟨(open_data_state_ne hopen1).1, (open_data_state_ne hopen1).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle cT0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L1 _ cT0 inc h4t1 hmatch).challenge_sync h4t1).2 config.receive_bytes key)
      (fun ht => (hthrottle ht).2.2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (open_data_state_ne hopen1).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (cT0.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t1).2.2.2.1
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).reports.pending ||
        after1.reports_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl hrep_after rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hAt hOT
    exact finish afterN _ htake hR1 hAt hOT
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, _⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := cT0) hopen1 hwf1 (rows1.cold_mask_sound _ _ curSlot)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 after1.rows i
    have hcurSlot := curSlot
    obtain ⟨-, -, -, hr1⟩ := hcurSlot
    rw [hr1] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := back' (some final)
      reports_owed := final.reports.pending || after1.reports_owed }
    have hrep' : s'.reports_owed = (after1.reports_owed || cT0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || after1.reports_owed) =
        (after1.reports_owed || cT0.reports.pending || final.reports.pending)
      cases hp : cT0.reports.pending with
      | false =>
        cases final.reports.pending <;> cases after1.reports_owed <;> rfl
      | true =>
        cases hro : after1.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := rel1.host_queue.reports_owed_sound hro i cT0 curSlot
          rw [hp] at this; cases this
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
      rw [hL1]; exact congrArg UScalar.val hclk1
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
      rw [eread']; simp
    let go : PeerFinGoStep := peerFinGoStep_of_inputs peerFinGoInputs
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      go (m := m) rel1 reads1 rows1 nb1 due1 curSlot
        hopen1 hcs_eq hmatch env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1 reads1
      rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
      (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
      rfl rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := procEv (slotRecordId i cT0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [hL1] at atS' onS'
    exact finish afterP esP htake relA atS' onS'

/-- Due open-data peer-`<FIN>` arrival discharge from `RowReads`  and
`peerFinKept_of_rowReads_live`, eliminating both `challengeCountOk` and
`peerFinKept`. -/
theorem peerFinDue_of_rowReads_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArrivePeerFinDue.peerFinDue_of_arms total timerTickRecordInputs
    timerTickDeferredReceipt peerFinDeferredControl
    (peerFinKept_of_rowReads_live rowReads peerFinGoInputs)

end CloseRowReads

end CloseDischarges

/-! ## Phase 4 composition (`PrepareStep`) -/

section TimersDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharges `TcpLayerTopTimersOfferRow.DueOfferReceipt` via
`TcpLayerTopTimersOfferRowInputs.dueOffer_of_tick_inputs` (`75c4c637d2`). -/
theorem dueOfferReceipt_of_tickInputs
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    TcpLayerTopTimersOfferRow.DueOfferReceipt mem laws config key :=
  TcpLayerTopTimersOfferRowInputs.dueOffer_of_tick_inputs mem timerTickRecordInputs
    timerTickDeferredReceipt

/-- Re-export of `TcpLayerTopTimersProgressWrap.prepare_records_of_empty_queue_offers_at_prior`
(`75c4c637d2`). -/
theorem prepare_records_of_empty_queue_offers_at_prior
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i now = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  obtain ⟨header, after, events, run, kept, timed, onTime, _⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_records_of_empty_queue_offers_at_prior mem now rel count
      counted empty (fun _ _ _ => True) (fun current prior i rel' at' lt' => by
        obtain ⟨len, next, evs, hrun, hkept, htimed, hon⟩ := offer current prior i rel' at' lt'
        exact ⟨len, next, evs, hrun, hkept, htimed, hon, fun _ _ => trivial⟩)
  exact ⟨header, after, events, run, kept, timed, onTime⟩

/-- Re-export of `TcpLayerTopTimersProgressWrap.prepare_records_of_deferred_owed_offers_at_prior`
(`75c4c637d2`). -/
theorem prepare_records_of_deferred_owed_offers_at_prior
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = TcpLayerTopTimersChosen.effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events,
        Tcp.offer mem current i (TcpLayerTopTimersChosen.effNow s now) = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) :=
  TcpLayerTopTimersProgressWrap.prepare_records_of_deferred_owed_offers_at_prior mem now rel
    positive mask deferred count counted offer

/-- Re-export of `TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior`
(`75c4c637d2`). -/
theorem prepare_records_of_offers_at_prior
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ asked current prior i, (asked = now ∨ asked = TcpLayerTopTimersChosen.effNow s now) →
      TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) :=
  TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior mem now rel count counted offer

/-- Assemble `TcpLayerTopPhases.PrepareStep`:
* Immediate owed-queue head (`s.owed_len > 0` and unblocked): 100% closed by
  `TcpLayerTopTimersProgressWrap.prepare_owed_reset_step`.
* Empty / deferred-owed host scan: routed through `prepare_records_of_offers_at_prior`
  and `TcpLayerTopTimersOfferRow.offer_row_records_at_prior` (`33dea911f4`, discharging
  `H19` `timerOfferRow` via `dueOfferReceipt_of_tickInputs`),
  all `o = none` obligations (`TcpLayerTopTimersFinished.prepare_none_continuations`),
  `.Reset` cold fallback (`TcpLayerTopTimersColdReset.timerResetColdFallback_live`,
  `5ef0b49d09`), `.Row` deferred (`TcpLayerTopTimersRowDeferred.timerRowDeferred_live`,
  `1a86d7f5ed`), and `.Row` header payload bounds
  (`TcpLayerTopTimersBurstHost.prepare_row_payload_bound`). -/
theorem prepareStep_live
    -- Backoff / R2 / ECN-release tick history inputs
    -- (`TcpLayerTopTimersTickRtoOk.offer_due_records` / `tick_records`).
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    -- Deferred first-send retransmit-timeout tick receipt.
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    -- Two-call `PLAN_AGAIN` idle-restart receipt (`TcpLayerTopTimersOfferRow.IdleRestartReceipt`).
    (timerIdleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    -- Per-row planner & retransmission-gate inputs (`TcpLayerTopTimersOfferRow.OfferRowInputs`).
    (timerOfferRowInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRow.OfferRowInputs row (TcpLayerTopTimersChosen.effNow s now))
    -- `Layer.emit` when `prepare` selects `.Row` (`TcpLayerTopTimersRowEmit.timer_row_emit`, `3cde7b3ca1`).
    (timerRowEmitInputs : TcpLayerTopTimersRowEmit.RowEmitInputs mem laws config key)
    -- `Layer.unsent` when `prepare` selects `.Row`.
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
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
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
      prepare_records_of_offers_at_prior now rel count counted (by
        intro _ asked current prior i hasked currRel priorAt _
        obtain ⟨found, back, read, mutRead⟩ := laws.rows.1 current.rows i
        cases found with
        | none =>
          refine ⟨none, current, [], ?_, (by simpa only [List.append_nil] using currRel),
            (fun _ hmem => by cases hmem), (fun hrec => by simpa only [List.append_nil] using hrec)⟩
          unfold Tcp.offer
          rw [mutRead, bind_ok]
          simp only [uncurry_apply_pair, laws.rows.2.2.2 current.rows i back mutRead]
        | some row =>
          exact TcpLayerTopTimersOfferRow.offer_row_records_at_prior mem now asked rel hasked
            currRel priorAt read
            (dueOfferReceipt_of_tickInputs timerTickRecordInputs timerTickDeferredReceipt)
            timerIdleRestart timerOfferRowInputs)
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          TcpLayerTopTimersColdReset.timerResetColdFallback_live now hd rel hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow, trivial, onTime,
          TcpLayerTopTimersRowEmit.timer_row_emit timerRowEmitInputs now hd at_ rel run hrow kept,
          timerRowUnsent now hd at_ rel run hrow kept,
          TcpLayerTopTimersRowDeferred.timerRowDeferred_live now hd at_ rel run hrow kept⟩
    · intro eq
      subst o
      exact TcpLayerTopTimersFinished.prepare_none_continuations mem now rel run kept onTime

/-- `PrepareStep` wired through `TcpLayerTopTimersPrepareCompose.prepareStep_of_live_inputs`
(`dd29c3a3da`), `TcpLayerTopTimersOfferRowInputs.offerRowInputs_of_residual` (`75c4c637d2`),
and `TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual` (`31d9a6f741`), reducing
`OfferRowInputs` to `OfferRowResidual` and `RowEmitInputs` to `RowEmitResidual`. -/
theorem prepareStep_of_offerResidual_live
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (timerIdleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual : TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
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
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  TcpLayerTopTimersPrepareCompose.prepareStep_of_live_inputs mem timerTickRecordInputs
    timerTickDeferredReceipt timerIdleRestart timerOfferRowResidual
    (TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual timerRowEmitResidual)
    timerRowUnsent

/-- Direct checked export of `TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs`
(assembles `TickDeferredReceipt` from `DeferredHostInputs` and `heldFuture`). -/
theorem tickDeferredReceipt_of_inputs_live
    (inputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs mem s cs)
    (heldFuture : TcpLayerTopTimersTickRtoOk.SelectedTickReceipt laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t,
        TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es)) :
    TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
  TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs inputs heldFuture

/-- `RowsInvPlus`-powered `PrepareStep` wired through
`TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`,
`TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs`, and
`TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual` (`31d9a6f741`), reducing
`TickRecordInputs` to `TickRecordResidual`, `TickDeferredReceipt` to `DeferredHostInputs`
+ `heldFuture`, `OfferRowInputs` to `OfferRowResidual`, and `RowEmitInputs` to
`RowEmitResidual`. -/
theorem prepareStep_of_plus_live
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (timerTickRecordResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerDeferredHostInputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
      (l : List (CallsEv Msg)) (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs mem s cs)
    (timerHeldFuture : TcpLayerTopTimersTickRtoOk.SelectedTickReceipt laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t,
        TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (timerIdleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual : TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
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
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs mem plusRecords
    timerTickRecordResidual
    (TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs
      timerDeferredHostInputs timerHeldFuture)
    timerIdleRestart timerOfferRowResidual
    (TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual timerRowEmitResidual)
    timerRowUnsent

end TimersDischarges

/-! ## Top assembly over the clean discharges (`tcp_meets_rfc_discharged`) -/

/-- Live composition of `TcpLayerTop.tcp_meets_rfc` through
`TcpLayerTopPhases.tcp_meets_rfc_of_producers` plugging in all checked producers on
`0ee73c513e` that do not import the two remaining pre-existing broken modules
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
    -- Cross-phase challenge window bound:
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    -- Phase 2 open-row arrival leaves (`dataDue_live` + `TcpLayerTopDataArriveQuiet` +
    -- `TcpLayerTopDataCloseDueCompose`,, eliminating `dataStillDue`):
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
    -- Phase 3 leaves (eliminating `lastAckFinAckedLog` and `peerFinKept`):
    (twRowFacts : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h → IsPhase3Arrival mem s b →
      TcpLayerTopCloseTwStay.TwRowFacts mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row
          (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    -- Phase 4 leaves:
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs ⟨hBuf, hRuns, hRows, hOwed⟩ config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt :
      TcpLayerTopTimersTickRtoOk.TickDeferredReceipt ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerIdleRestart :
      TcpLayerTopTimersOfferRow.IdleRestartReceipt mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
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
    prepareStep_of_offerResidual_live timerTickRecordInputs timerTickDeferredReceipt timerIdleRestart
      timerOfferRowResidual timerRowEmitResidual timerRowUnsent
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
    (dataArrive_live hprepTotal timerTickRecordInputs timerTickDeferredReceipt dataDeferredControl
      challengeCountOk dataQuietGoInputs)
    (closeInputs_live hprepTotal challengeCountOk twRowFacts closeGoInputs peerFinGoInputs
      timerTickRecordInputs timerTickDeferredReceipt
      closingDueDeferredControl peerFinDeferredControl)
    hprep

/-! ## `TcpLayerTopRowsInvPlus` carrier (`tcp_meets_rfc_plus_discharged`) -/

/-- Per-transition `TcpLayerTopRowsInvPlus.TcpTopInvPlus` preservation obligations for
the transitions not yet carrying a `_plus` witness (with `.ProbeDue` arrivals already
discharged via `TcpLayerTopRowsInvPlusArrive.arrive_probe_due_plus` (`0e492f84d2`), and
`Send`, `Receive`, `Close`, and `Abort` already discharged unconditionally via
`TcpLayerTopDataSend.call_send_plus`, `TcpLayerTopDataRecv.call_receive_plus`,
`TcpLayerTopCloseCall.call_close_plus` (`9d4b1d5d4b`), and
`TcpLayerTopCloseAbort.call_abort_plus` (`f768ca2744`)). -/
structure RecordsPreserved {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  arrive : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {b : Bl} {a},
    (∀ p pn, b ≠ .ProbeDue p pn) →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    (tcpTakes mem).arrive s now b = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' (l ++ es) h'
  release : ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {k?},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l' h' →
    (tcpTakes mem).HoldsInst.release s' now k? = ok s'' →
    TcpTopRel mem laws config key s'' (l' ++ es') h'' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s'' (l' ++ es') h''
  refused : ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h' h'' : List LayerEv}
    {now : U64} {why},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l' h' →
    (tcpTakes mem).refused s' now why = ok s'' →
    TcpTopRel mem laws config key s'' (l' ++ es') h'' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s'' (l' ++ es') h''
  call_open_active : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now
      (.OpenActive row la lp ra rp, data, out)
  call_open_passive : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16) (bound : fictionet_interface_streams.tcp.TcpBound)
    (data out : Slice U8),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now
      (.OpenPassive row lp bound, data, out)
  call_status : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now (.Status nm, data, out)
  call_set : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8),
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TcpLayerTopRowsInvPlus.CallOblPlus mem laws config key s l h now (.Set nm setting, data, out)
  pull : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {p},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    (tcpTakes mem).pull s now = ok (p, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' (l ++ es) h'
  prepare : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {o},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    (tcpTakes mem).LayerInst.prepare s now = ok (o, s') →
    TcpTopRel mem laws config key s' (l ++ es) h →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' (l ++ es) h
  emit : ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h h'' : List LayerEv}
    {now : U64} {out out' : Slice U8},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l' h →
    (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') →
    TcpTopRel mem laws config key s'' (l' ++ es') h'' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s'' (l' ++ es') h''
  unsent : ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h h'' : List LayerEv}
    {now : U64} {f : Nr},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l' h →
    (tcpTakes mem).LayerInst.unsent s' now f = ok s'' →
    TcpTopRel mem laws config key s'' (l' ++ es') h'' →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s'' (l' ++ es') h''
  deferred : ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l' h →
    (tcpTakes mem).LayerInst.deferred s' now = ok s'' →
    TcpTopRel mem laws config key s'' (l' ++ es') h →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s'' (l' ++ es') h
  unblocked : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    (tcpTakes mem).LayerInst.unblocked s = ok s' →
    TcpTopRel mem laws config key s' l h →
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s' l h

/-- `TwRowFacts` discharged directly from `TcpLayerTopRowsInvPlus.TcpTopInvPlus` via
`RowsInvPlus.reads` (`TcpLayerTopRowReads.RowReads.tw_probes_zero` and `ecn_off_quiet`). -/
theorem twRowFacts_of_tcpTopInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b where
  idle_off_probes i row hasFin sel htw _ := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      ((rowsPlus.1.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact (rowsPlus.reads hslot last).tw_probes_zero htw
  ecn_off_quiet i row hasFin sel htw := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      ((rowsPlus.1.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact (rowsPlus.reads hslot last).ecn_off_quiet four

/-- Thread `TcpLayerTopRowsInvPlus.TcpTopInvPlus` through `MeetsRfc`, allowing Phase 3
close-arrival producers (`closeInputsPlus`) to read `TcpTopInvPlus` (`RowsInvPlus.reads`) directly,
and wiring `call_send_plus`, `call_receive_plus`, `call_abort_plus`, and `call_close_stale_records`
(`f768ca2744`). -/
theorem tcp_meets_rfc_plus_of_close_with_paths {M Bf Rn Rw Ow : Type}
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
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataArrive : DataArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (closeInputsPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (prepare : PrepareStep mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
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
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let p2 := phase_two_data dataArrive
  let p4 := phase_four_timers prepare
  refine ⟨TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key,
    TcpLayerTopRowsInvPlus.tcp_new_inv_plus hBuf hRuns hRows hOwed config arenas key s₀ start, ?_⟩
  refine
    { kept := fun hRel => hRel.toRel.kept
      arrive := fun {s l h} now b hRel => by
        cases b with
        | ProbeDue p pn =>
          obtain ⟨a, s', ha, hh, ⟨es, hr, hat, hon, hhe, hrf⟩ | h2⟩ :=
            TcpLayerTopRowsInvPlusArrive.arrive_probe_due_plus now p pn hRel
          · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
          · exact ⟨a, s', ha, hh, Or.inr h2⟩
        | Upward u =>
          have hnotProbe : ∀ p pn, (fictionet_interface_datagrams.Up.Upward u : Bl) ≠ .ProbeDue p pn :=
            fun _ _ h0 => by cases h0
          have hObl : ArriveObl mem laws config key s l h now (.Upward u) := by
            cases u with
            | Error protocol error =>
              exact TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_impl now protocol error hRel
            | Transport protocol dg =>
              let arrival : Bl := .Upward (.Transport protocol dg)
              by_cases h2 : IsPhase2Arrival mem s arrival
              · exact p2.arrive_data now arrival hRel.toRel h2
              · by_cases h3 : IsPhase3Arrival mem s arrival
                · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now arrival hRel.toRel h3
                    (closeInputsPlus now arrival hRel h3)
                · exact handshakeTransport now protocol dg hRel.toRel ⟨h2, h3⟩
          obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
          rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
          · let hRel' := records.arrive hnotProbe hRel ha hr
            refine ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hRel', hat, hon, ?_, ?_⟩⟩
            · intro hheld
              obtain ⟨hdrop, hheldPart⟩ := hhe hheld
              obtain ⟨s1, es1, hrel1, hr1, hat1, hon1⟩ := hdrop
              refine ⟨⟨s1, es1, hrel1, records.release hRel' hrel1 hr1, hat1, hon1⟩, ?_⟩
              obtain ⟨o, hheldEq, hheldCases⟩ := hheldPart
              refine ⟨o, hheldEq, fun x hx => ?_⟩
              obtain ⟨⟨s2, es2, hrel2, hr2, hat2, hon2⟩, hback⟩ := hheldCases x hx
              refine ⟨⟨s2, es2, hrel2, records.release hRel' hrel2 hr2, hat2, hon2⟩, ?_⟩
              intro why hwhy
              obtain ⟨k, hkr, s3, es3, hrel3, hr3, hat3, hon3⟩ := hback why hwhy
              exact ⟨k, hkr, s3, es3, hrel3, records.release hRel' hrel3 hr3, hat3, hon3⟩
            · intro x hup why hwhy
              obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
              exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩
          · rcases h2 with ⟨ha', howes, hctrl, es, hr, hat, hon⟩
            exact ⟨a, s', ha, hh, Or.inr ⟨ha', howes, hctrl, es,
              records.arrive hnotProbe hRel ha hr, hat, hon⟩⟩
      call := fun {s l h} now q _ hRel => by
        rcases q with ⟨c, data, out⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact records.call_open_active now row la lp ra rp data out hRel
        | OpenPassive row lp bound =>
          exact records.call_open_passive now row lp bound data out hRel
        | Send nm urgent =>
          exact TcpLayerTopDataSend.call_send_plus now nm urgent data out hRel
        | Receive nm =>
          exact TcpLayerTopDataRecv.call_receive_plus now nm data out hRel
        | Close nm =>
          exact TcpLayerTopCloseCall.call_close_plus now nm data out hRel
        | Abort nm =>
          exact TcpLayerTopCloseAbort.call_abort_plus now nm data out hRel
        | Status nm =>
          exact records.call_status now nm data out hRel
        | Set nm setting =>
          exact records.call_set now nm setting data out hRel
      pull := fun now hRel => by
        obtain ⟨p, s', es, hpull, hr, hat, hon, hrf⟩ :=
          TcpLayerTopClosePullStep.pull_step now hRel.toRel
        let hRel' := records.pull hRel hpull hr
        refine ⟨p, s', es, hpull, hRel', hat, hon, ?_⟩
        intro x hp why hwhy
        obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hp why hwhy
        exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => by
        obtain ⟨o, s', es, hprep, hr, hat, hsome, hnone⟩ := p4.prepare_step now hRel.toRel
        let hRel' := records.prepare hRel hprep hr
        refine ⟨o, s', es, hprep, hRel', hat, ?_, hnone⟩
        intro hd ho
        obtain ⟨hlen, htrue, hon, hemit, hunsent, hdef⟩ := hsome hd ho
        refine ⟨hlen, htrue, hon, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', es', he, hlen', hr'', hat', hon'⟩ := hemit out hout
          exact ⟨s'', out', es', he, hlen', records.emit hRel' he hr'', hat', hon'⟩
        · intro f
          obtain ⟨s'', es', hu, hr'', hat', hon'⟩ := hunsent f
          exact ⟨s'', es', hu, records.unsent hRel' hu hr'', hat', hon'⟩
        · obtain ⟨s'', es', hd', hr'', hat', hon'⟩ := hdef
          exact ⟨s'', es', hd', records.deferred hRel' hd' hr'', hat', hon'⟩
      unblocked := fun hRel => by
        obtain ⟨s', hu, hr⟩ := p4.unblocked_step hRel.toRel
        exact ⟨s', hu, records.unblocked hRel hu hr⟩
      wake := fun hRel => p4.wake_step hRel.toRel
      progress := by
        obtain ⟨rank, burst, h1, h2, h3, h4, h5, h6⟩ := p4.progress_step
        exact ⟨rank, burst,
          fun now s' hRel => h1 now s' hRel.toRel,
          fun now s' hRel => h2 now s' hRel.toRel,
          fun now s' hRel => h3 now s' hRel.toRel,
          fun now s' s'' w hRel => h4 now s' s'' w hRel.toRel,
          fun now hd s' out s'' out' hRel => h5 now hd s' out s'' out' hRel.toRel,
          fun now hd s' f s'' hRel => h6 now hd s' f s'' hRel.toRel⟩ }

/-- Preserve the Phase 1 producer interface while the carried dispatcher uses
the selected row's path evidence for ICMP arrivals. -/
theorem tcp_meets_rfc_plus_of_close_plus {M Bf Rn Rw Ow : Type}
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
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openActive : OpenActive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openPassive : OpenPassive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataArrive : DataArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (closeInputsPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (prepare : PrepareStep mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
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
  let phase := phase_one_handshake icmpArrive handshakeTransport openActive openPassive
  exact tcp_meets_rfc_plus_of_close_with_paths mem hBuf hRuns hRows hOwed config arenas key s₀ start
    (fun now protocol dg rel used => phase.arrive_handshake now (.Upward (.Transport protocol dg)) rel used)
    dataArrive closeInputsPlus prepare records

/-- Thread `TcpLayerTopRowsInvPlus.TcpTopInvPlus` directly through `MeetsRfc` from the
checked Phase 1–4 producer bundles and `RecordsPreserved`. -/
theorem tcp_meets_rfc_plus_of_producers {M Bf Rn Rw Ow : Type}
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
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openActive : OpenActive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openPassive : OpenPassive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataArrive : DataArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (closeInputs : CloseInputs mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (prepare : PrepareStep mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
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
        Rel :=
  tcp_meets_rfc_plus_of_close_plus mem hBuf hRuns hRows hOwed config arenas key s₀ start
    icmpArrive handshakeTransport openActive openPassive dataArrive
    (fun now b hRel h3 => closeInputs now b hRel.toRel h3) prepare records

/-- Derive `TickRecordInputs` at `effNow s now` from `RowsInvPlus` and
`TcpLayerTopTimersTickRecordInputs.TickRecordResidual` (`dfbb2bdaf4`). -/
theorem timerTickRecordInputs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i row)
    (res : TcpLayerTopTimersTickRecordInputs.TickRecordResidual laws cs i row
      (TcpLayerTopTimersChosen.effNow s now)) :
    TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
      (TcpLayerTopTimersChosen.effNow s now) :=
  TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus now rel reads rowsPlus slot res

/-- Phase 3 `CloseArrivalInputs` on `TcpTopInvPlus` (`RowsInvPlus`) from `RowReads`
, discharging `twRowFacts` via
`twRowFacts_of_tcpTopInvPlus`, `twNoRoom` via `time_wait_no_room`, `closeCrossingSynAck`
via `crossingSynAck_false_of_synchronized`, `unaIssCrossingOffers` via
`unaIssCrossingOffers_live`, `lastAckFinAckedLog` via `lastAck_arrival_quiet_of_rowReads_live`
and `lastAckDue_of_rowReads_live`, `peerFinKept` via `peerFinDue_of_rowReads_live`, and all
Phase 3 challenge-ACK obligations from `rowReads`. -/
theorem closeInputs_plus_of_rowReads_live {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key s l h now b := by
  intro s l h now b hRelPlus h3
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  exact TcpLayerTopCloseArrivalInputs.close_arrival_inputs now b hRelPlus.toRel total
    { time_wait_due_listener :=
        TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener hRelPlus.toRel total hoffer
      time_wait_stay :=
        TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_tcpTopInvPlus hRelPlus b)
      time_wait_retransmit := fun _ _ _ sel htw => by
        obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
        exact hact.2.2.2.tw_retransmit_clear htw
      time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
      time_wait_challenge := fun i row _ _ htw _ inc act =>
        have four : HasFourTuple row.state := by rw [htw]; trivial
        ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2,
          ((rowReads l (slotRecordId i row) row inc four act.2.2.2).challenge_sync four).2
            config.receive_bytes key⟩
      time_wait_no_room :=
        TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room now b hRelPlus.toRel h3
      closing := fun i row hasFin sel hcl => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b hRelPlus.toRel sel (.inl hcl) hquiet
            (closeGoStep_of_inputs_live closeGoInputs)
            (fun hu L nm inc hm =>
              TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live
                (mem := mem) (laws := laws) now row L nm inc (.inl hcl) hu hm)
            (fun L nm inc hm =>
              have four : HasFourTuple
                  ({ row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } :
                    conn.Conn Bf Rn).state := by
                show HasFourTuple row.state; rw [hcl]; trivial
              ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                ((rowReads L nm
                  { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
                  inc four hm).challenge_sync four).2 config.receive_bytes key⟩)
            (fun hla => absurd (hcl.symm.trans hla) (by intro h0; cases h0))
        · exact closingDue_of_rowReads_live total rowReads closeGoInputs
            timerTickRecordInputs timerTickDeferredReceipt closingDueDeferredControl
            now b hRelPlus.toRel h3 i row hasFin sel hcl (Classical.not_not.mp hquiet)
      last_ack := fun i row hasFin sel hla => by
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · exact lastAck_arrival_quiet_of_rowReads_live rowReads closeGoInputs
            now b hRelPlus.toRel sel hla hquiet
        · exact lastAckDue_of_rowReads_live total rowReads closeGoInputs timerTickRecordInputs
            timerTickDeferredReceipt now b hRelPlus.toRel h3 i row hasFin sel hla
            (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        have four : HasFourTuple
            ({ row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } :
              conn.Conn Bf Rn).state :=
          TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
        TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b hRelPlus.toRel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun _ _ _ _ hm => hm.crossing_offers four)
          (fun L nm inc hm =>
            ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
              ((rowReads L nm
                { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
                inc four hm).challenge_sync four).2 config.receive_bytes key⟩)
          (fun hdue => peerFinDue_of_rowReads_live total rowReads peerFinGoInputs
            timerTickRecordInputs timerTickDeferredReceipt peerFinDeferredControl
            now b hRelPlus.toRel h3 i row sel hopen hdue) }

/-- Full `TcpLayerTopRowsInvPlus.TcpTopInvPlus` top assembly plugging in all checked
discharges on `rel/main-candidate` (wiring `closeInputs_plus_of_rowReads_live`,
`prepareStep_of_plus_live`, `TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs`,
and `TcpLayerTopDataCloseDueCompose`,
eliminating `twRowFacts`, `twNoRoom`, `closeCrossingSynAck`, `unaIssCrossingOffers`,
`dataQuietEst`, `dataQuietOther`, `dataStillDue`, `closingDue`, `closingDueSurvive`,
`lastAckDue`, `lastAckDueSurvive`, `lastAckFinAckedLog`, `peerFinKept`, `timerOfferRow`,
`timerRowEmit`, `timerRowDeferred`, `timerResetColdFallback`, `challengeCountOk`,
`.ProbeDue` arrivals, and `call` on `Send`, `Receive`, `Close`, and `Abort`, and reducing
`timerTickRecordInputs` to `TickRecordResidual` and `timerTickDeferredReceipt` to
`DeferredHostInputs` + `heldFuture`). -/
theorem tcp_meets_rfc_plus_discharged {M Bf Rn Rw Ow : Type}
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
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (timerTickRecordResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerDeferredHostInputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
      (l : List (CallsEv Msg)) (h : List LayerEv),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs mem s cs)
    (timerHeldFuture : TcpLayerTopTimersTickRtoOk.SelectedTickReceipt
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t,
        TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (timerIdleRestart :
      TcpLayerTopTimersOfferRow.IdleRestartReceipt mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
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
    prepareStep_of_plus_live (fun rel reads _ => (plusRecords rel reads).2)
      timerTickRecordResidual timerDeferredHostInputs timerHeldFuture timerIdleRestart
      timerOfferRowResidual timerRowEmitResidual timerRowUnsent
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprep now rel
    exact ⟨o, s', run⟩
  have htickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now) := by
    intro s l h cs now i row rel reads slot
    exact timerTickRecordInputs_of_rowsInvPlus now rel reads (plusRecords rel reads) slot
      (timerTickRecordResidual now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    tickDeferredReceipt_of_inputs_live timerDeferredHostInputs timerHeldFuture
  exact tcp_meets_rfc_plus_of_close_plus mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (dataArrive_of_rowReads_live hprepTotal htickInputs htickDeferred dataDeferredControl
      rowReads dataQuietGoInputs)
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprep
    records

#print axioms dg_ipVersion_of_addresses
#print axioms listenerTimestamp_of_rowMatchesInc
#print axioms synAckTextArriveOk_live
#print axioms connected_synSent_live
#print axioms arrive_synSent_synAck_bare_live
#print axioms synSentFacts_of_rowsInvPlus_live
#print axioms synRecvGoStepSyn_discharge
#print axioms synRecvProcArmTaken_of_go
#print axioms connected_synRecv_live
#print axioms challengeCount_of_rowsInvPlus_live
#print axioms synRecvUnsent_of_rowReads_live
#print axioms connected_synRecv_live_of_rowReads
#print axioms data_kept_arm_live
#print axioms openDataGoInputs_of_dataQuietGoInputs
#print axioms dataDue_live
#print axioms dataArrive_live
#print axioms dataQuiet_open_step_of_rowReads
#print axioms dataStillDue_of_rowReads_live
#print axioms dataDue_of_rowReads_live
#print axioms dataArrive_of_rowReads_live
#print axioms closeGoStep_of_inputs_live
#print axioms lastAck_fin_acked_closed_live
#print axioms closingDue_live
#print axioms lastAckDue_live
#print axioms peerFinDue_live
#print axioms closeInputs_live
#print axioms closingDue_of_rowReads_live
#print axioms lastAckDue_of_rowReads_live
#print axioms lastAck_arrival_quiet_of_rowReads_live
#print axioms peerFinKept_of_rowReads_live
#print axioms peerFinDue_of_rowReads_live
#print axioms dueOfferReceipt_of_tickInputs
#print axioms prepare_records_of_empty_queue_offers_at_prior
#print axioms prepare_records_of_deferred_owed_offers_at_prior
#print axioms prepare_records_of_offers_at_prior
#print axioms prepareStep_live
#print axioms prepareStep_of_offerResidual_live
#print axioms tickDeferredReceipt_of_inputs_live
#print axioms prepareStep_of_plus_live
#print axioms tcp_meets_rfc_discharged
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms tcp_meets_rfc_plus_of_close_with_paths
#print axioms tcp_meets_rfc_plus_of_close_plus
#print axioms tcp_meets_rfc_plus_of_producers
#print axioms timerTickRecordInputs_of_rowsInvPlus
#print axioms closeInputs_plus_of_rowReads_live
#print axioms tcp_meets_rfc_plus_discharged

end TcpLayerTopAssemblyDischarges
