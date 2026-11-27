import TcpLayerTopPhases
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopHandshakeOpen
import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstReact
import TcpLayerTopHandshakeSynSentCompose
import TcpLayerTopHandshakeSynRecvConnected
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
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersPrepareCompose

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
    `offerRowInputs_of_residual` into `IdleRestartReceipt` and 5-clause `OfferRowResidual`),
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

/-- Discharge the SYN-SENT continuation through the selected process and timer paths. -/
theorem connected_synSent_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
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
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (crossingOk : TcpLayerTopHandshakeSynSentCrossingArrive.CrossingRowOk)
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk) :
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
  TcpLayerTopHandshakeSynSentCompose.connected_synSent_of_process now rel prepareTotal
    synSentUnsent
    (fun _ _ _ reads _ slotSome _ =>
      timerTickRecordInputs now rel reads slotSome)
    pathRoom crossingOk facts react text

/-- Direct checked export of `TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare`
(`b006c59a42`: quiet sent `SYN-SENT` bare `<SYN,ACK>` arrival moving the row to
`ESTABLISHED` with no reply). -/
theorem arrive_synSent_synAck_bare_live
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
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
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare rel target state sent quiet
    controls facts react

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
`TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due` (H02.5, `80f8b1ead5`),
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
    (synRecvUnsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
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
  refine TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel hprep
    synRecvUnsent
    (TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due rel hprep synRecvUnsent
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
        hco := fun _ _ _ _ hsr _ hm =>
          hm.crossing_offers (by rw [hsr]; trivial)
        hnc := fun _ slotSome hsr hawaited hm hpassive =>
          synRecvNoCrossSynAck _ _ slotSome hsr hawaited _ hm hpassive
        hchallenge := fun _ _ _ hm =>
          ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
            challengeCountOk _ _ _ _ hm⟩
        hprocTaken := synRecvProcArmTaken_of_go hgo })
    synRecvAwaited
    (fun _ _ _ hsr _ _ _ _ _ hm =>
      hm.crossing_offers (by rw [hsr]; trivial))
    (fun at_ row slotSome hsr hawaited inc hm hpassive =>
      synRecvNoCrossSynAck at_ row slotSome hsr hawaited inc hm hpassive)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo) ?_
  intro at_ row _ _ inc hm
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    challengeCountOk l (slotRecordId at_ row) row inc hm⟩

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

/-- `connected_synRecv_live` with BOTH `challengeCountOk` and `synRecvNoCrossSynAck`
discharged from `RowReads` (`3a4e8e69d5`) and `synRecvCrossingOffers` discharged from
`RowMatchesInc.crossing_offers` (`fb4059ea3c`). -/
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
    (synRecvUnsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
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
  refine TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel hprep
    synRecvUnsent
    (TcpLayerTopHandshakeSynRecvDue.arrive_synRecv_due rel hprep synRecvUnsent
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
        hco := fun _ _ _ _ hsr _ hm =>
          hm.crossing_offers (by rw [hsr]; trivial)
        hnc := fun _ _ hsr hawaited hm hpassive =>
          have four : HasFourTuple _ := by rw [hsr]; trivial
          (rowReads _ _ _ _ four hm).crossing_taken hsr hpassive hawaited
        hchallenge := fun _ _ hsr hm =>
          have four : HasFourTuple _ := by rw [hsr]; trivial
          ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
            ((rowReads _ _ _ _ four hm).challenge_sync four).2 config.receive_bytes key⟩
        hprocTaken := synRecvProcArmTaken_of_go hgo })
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
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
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
        hroute1 relP clockP targets1 open1 hfixed hper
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

/-- Due open-data arrival discharge combining
`TcpLayerTopDataArriveDueClose.dataDue_of_arms` (`66845b8311`), `data_kept_arm_live`,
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
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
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
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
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
        hb ha hn hd hsy hce hroute relP clockP targets1 hs hnotdue =>
        TcpLayerTopDataArriveQuiet.dataQuietEst_live challengeCountOk dataQuietGoInputs
          now b rel proto dg src dst net bytes sy ce base effective at_ row
          hb ha hn hd unicast hsy hce hroute relP clockP targets1 hs hnotdue)
      (fun now b rel unicast proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd hsy hce hroute relP clockP targets1 hs hnotdue =>
        TcpLayerTopDataArriveQuiet.dataQuietOther_live challengeCountOk dataQuietGoInputs
          (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))
          now b rel proto dg src dst net bytes sy ce base effective at_ row
          hb ha hn hd unicast hsy hce hroute relP clockP targets1 hs hnotdue)
      dataStillDue)

/-- Assemble `TcpLayerTopPhases.DataArrive` via
`TcpLayerTopDataArriveQuiet.dataArrive_of_due_and_go` (`996ca4cb86`), `dataDue_live`,
and `TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (`fb4059ea3c`,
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
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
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
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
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
    DataArrive mem laws config key :=
  TcpLayerTopDataArriveQuiet.dataArrive_of_due_and_go
    (dataDue_live total timerTickRecordInputs timerTickDeferredReceipt dataDeferredControl
      challengeCountOk dataQuietGoInputs dataStillDue)
    challengeCountOk dataQuietGoInputs
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))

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

/-- Due `LastAck` arrival discharge combining
`TcpLayerTopCloseArriveClosingDueClose.arrive_lastAck_due_closed` (`763008b35d`) and
`TcpLayerTopCloseArriveClosingDueSurvive.lastAckDueSurvive_live` (`5d6da60fdd`). -/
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
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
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
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel phase i row hasFin sel hla hdue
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
  · exact TcpLayerTopCloseArriveClosingDueSurvive.lastAckDueSurvive_live challengeCountOk
      closeGoInputs timerTickRecordInputs timerTickDeferredReceipt lastAckFinAckedLog
      now b rel phase i row hasFin sel hla hdue hcloses

/-- Due open-data peer-`<FIN>` arrival discharge wrapping
`TcpLayerTopCloseArrivePeerFinDue.peerFinDue_of_arms` (`63573c4838`). -/
theorem peerFinDue_live
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key)
    (peerFinKept : TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArrivePeerFinDue.peerFinDue_of_arms total timerTickRecordInputs
    timerTickDeferredReceipt peerFinDeferredControl peerFinKept

/-- Assemble `TcpLayerTopPhases.CloseInputs` from `TcpLayerTopCloseArrivalInputs.close_inputs`,
`TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener`, `RowMatchesInc.settings_reads`,
`RowMatchesInc.tw_retransmit_clear`, `TcpLayerTopCloseTwStay.time_wait_stay`,
`TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room` (`e226644ec2`),
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` (`fb4059ea3c`),
`TcpLayerTopCloseArriveClosingArms.close_arrival_quiet`,
`TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed` (`abd0126810`),
`closingDue_live`, `lastAckDue_live` (`763008b35d` + `5d6da60fdd`),
`TcpLayerTopCloseArrivePeerFin.peerFin_arrival` (with `closeCrossingSynAck` discharged via
`TcpProtoSpec.crossingSynAck_false_of_synchronized`), and `peerFinDue_live` (`63573c4838`). -/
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
    -- Endpoint log for a `LastAck` ACK of our FIN (when `close_arrival_quiet` /
    -- `lastAckDueSurvive_live` invoke `log` without forwarding `FinAckedRun`;
    -- the `FinAckedRun` case on quiet `last_ack` is discharged directly below by
    -- `TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed`):
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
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
    -- Due timer branch of a `peerFin` arrival (`63573c4838`):
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key)
    (peerFinKept : TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem laws config key) :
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
        · by_cases hacked : ∀ dg src dst net bytes decoded sg,
              TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
              TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row decoded sg bytes
                (TcpLayerTopCloseArriveCommon.dgCeBit dg)
                (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now)
          · exact lastAck_fin_acked_closed_live now b rel sel hla hquiet hacked
          · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b rel sel (.inr hla) hquiet
              (closeGoStep_of_inputs_live closeGoInputs)
              (fun hu => by
                obtain ⟨_, _, rows, _, _⟩ := rel.witness
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
                have hft : HasFourTuple row.state := by
                  cases hst : row.state <;> simp [HasFourTuple, hst] at hla ⊢
                rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h | h | h | h <;>
                  rw [h] at hla <;> cases hla)
              (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                challengeCountOk L nm
                  { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
              (fun _ => lastAckFinAckedLog now b i row hasFin rel sel hla)
        · exact lastAckDue_live total challengeCountOk closeGoInputs timerTickRecordInputs
            timerTickDeferredReceipt lastAckFinAckedLog now b rel phase i row hasFin sel hla
            (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b rel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun _ _ _ _ hm =>
            hm.crossing_offers (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen))
          (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
            challengeCountOk L nm
              { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
          (fun hdue => peerFinDue_live total timerTickRecordInputs timerTickDeferredReceipt
            peerFinDeferredControl peerFinKept now b rel phase i row sel hopen hdue) }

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

/-- Due `LastAck` arrival discharge from `RowReads` (`3a4e8e69d5`), eliminating
`challengeCountOk`. -/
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
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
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
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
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
    refine TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due_full now b rel sel (.inr hla)
      hdue
      (TcpLayerTopCloseArriveClosingDueSurvive.closingDue_tickOut
        timerTickRecordInputs timerTickDeferredReceipt hdue)
      hkept
      (closeGoStep_of_inputs_live closeGoInputs)
      (fun hcl => absurd (hla.symm.trans hcl) conn.State.noConfusion)
      (fun row1 hrun1 L nm inc hm1 =>
        have four1 : HasFourTuple row1.state := by rw [hkept row1 hrun1, hla]; trivial
        ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
          ((rowReads L nm row1 inc four1 hm1).challenge_sync four1).2 config.receive_bytes key⟩)
      (fun _ row1 _ s2 L2 cs inc rel2 sel2 hla1 hclk2 hact dg src dst net bytes decoded sg segSpec harr hrec => ?_)
    have harr2 : TcpLayerTopCloseArriveClosingLastAck.arrivalClock s2
        (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now) =
        TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now := by
      unfold TcpLayerTopCloseArriveClosingLastAck.arrivalClock
      rw [hclk2]
      exact ite_eq_right (Nat.lt_irrefl _)
    simpa only [harr2] using
      lastAckFinAckedLog (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now) b i row1 hasFin
        rel2 sel2 hla1 cs inc hact dg src dst net bytes decoded sg segSpec harr hrec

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

/-- `RowsInvPlus`-powered `PrepareStep` wired through
`TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs` (`dd29c3a3da`) and
`TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual` (`31d9a6f741`), reducing
`TickRecordInputs` to `TickRecordResidual`, `OfferRowInputs` to `OfferRowResidual`, and
`RowEmitInputs` to `RowEmitResidual`. -/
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
  TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs mem plusRecords
    timerTickRecordResidual timerTickDeferredReceipt timerIdleRestart timerOfferRowResidual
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
    -- Phase 2 open-row arrival leaves (`dataDue_live` + `TcpLayerTopDataArriveQuiet`, `996ca4cb86`):
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
    (dataStillDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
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
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after ((l ++ prelude) ++ es)
            (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    -- Phase 3 leaves:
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
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
        config key s l b i row hasFin →
      row.state = .LastAck →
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
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (peerFinKept : TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem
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
      challengeCountOk dataQuietGoInputs dataStillDue)
    (closeInputs_live hprepTotal challengeCountOk twRowFacts closeGoInputs peerFinGoInputs
      timerTickRecordInputs timerTickDeferredReceipt
      closingDueDeferredControl lastAckFinAckedLog peerFinDeferredControl peerFinKept)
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
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let p1 := phase_one_handshake icmpArrive handshakeTransport openActive openPassive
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
            by_cases h2 : IsPhase2Arrival mem s (.Upward u)
            · exact p2.arrive_data now (.Upward u) hRel.toRel h2
            · by_cases h3 : IsPhase3Arrival mem s (.Upward u)
              · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now (.Upward u) hRel.toRel h3
                  (closeInputsPlus now (.Upward u) hRel h3)
              · exact p1.arrive_handshake now (.Upward u) hRel.toRel ⟨h2, h3⟩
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
(`3a4e8e69d5` + `fb4059ea3c`), discharging `twRowFacts` via `twRowFacts_of_tcpTopInvPlus`,
`twNoRoom` via `time_wait_no_room`, `closeCrossingSynAck` via
`crossingSynAck_false_of_synchronized`, `unaIssCrossingOffers` via
`unaIssCrossingOffers_live`, and all Phase 3 challenge-ACK obligations from `rowReads`. -/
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
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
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
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem laws config key)
    (peerFinKept : TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem laws config key) :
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
        · by_cases hacked : ∀ dg src dst net bytes decoded sg,
              TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
              TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row decoded sg bytes
                (TcpLayerTopCloseArriveCommon.dgCeBit dg)
                (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now)
          · exact lastAck_fin_acked_closed_live now b hRelPlus.toRel sel hla hquiet hacked
          · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b hRelPlus.toRel sel (.inr hla) hquiet
              (closeGoStep_of_inputs_live closeGoInputs)
              (fun hu _ _ _ _ => by
                obtain ⟨_, _, rows, _, _⟩ := hRelPlus.toRel.witness
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
                have hft : HasFourTuple row.state := by rw [hla]; trivial
                rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h | h | h | h <;>
                  exact absurd (hla.symm.trans h) (by intro h0; cases h0))
              (fun L nm inc hm =>
                have four : HasFourTuple
                    ({ row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } :
                      conn.Conn Bf Rn).state := by
                  show HasFourTuple row.state; rw [hla]; trivial
                ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                  ((rowReads L nm
                    { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
                    inc four hm).challenge_sync four).2 config.receive_bytes key⟩)
              (fun _ => lastAckFinAckedLog now b i row hasFin hRelPlus.toRel sel hla)
        · exact lastAckDue_of_rowReads_live total rowReads closeGoInputs timerTickRecordInputs
            timerTickDeferredReceipt lastAckFinAckedLog now b hRelPlus.toRel h3 i row hasFin sel hla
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
          (fun hdue => peerFinDue_live total timerTickRecordInputs timerTickDeferredReceipt
            peerFinDeferredControl peerFinKept now b hRelPlus.toRel h3 i row sel hopen hdue) }

/-- Full `TcpLayerTopRowsInvPlus.TcpTopInvPlus` top assembly plugging in all checked
discharges on `rel/main-candidate` (eliminating `twRowFacts`, `twNoRoom`,
`closeCrossingSynAck`, `unaIssCrossingOffers`, `dataQuietEst`, `dataQuietOther`,
`closingDue`, `closingDueSurvive`, `lastAckDue`, `lastAckDueSurvive`, `timerOfferRow`,
`timerRowEmit`, `timerRowDeferred`, `timerResetColdFallback`, `.ProbeDue` arrivals,
and `call` on `Send`, `Receive`, `Close`, and `Abort`). -/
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
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputs : TcpLayerTopDataArriveQuiet.DataQuietGoInputs)
    (dataStillDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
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
        TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after ((l ++ prelude) ++ es)
            (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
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
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
        config key s l b i row hasFin →
      row.state = .LastAck →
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
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (peerFinKept : TcpLayerTopCloseArrivePeerFinDue.PeerFinKeptArm mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs ⟨hBuf, hRuns, hRows, hOwed⟩ config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
    prepareStep_of_offerResidual_live timerTickRecordInputs timerTickDeferredReceipt timerIdleRestart
      timerOfferRowResidual timerRowEmitResidual timerRowUnsent
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprep now rel
    exact ⟨o, s', run⟩
  exact tcp_meets_rfc_plus_of_close_plus mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (dataArrive_live hprepTotal timerTickRecordInputs timerTickDeferredReceipt dataDeferredControl
      challengeCountOk dataQuietGoInputs dataStillDue)
    (fun {s l h} now b hRelPlus h3 => by
      have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
        fun _ _ _ _ hm => hm.settings_reads.1
      exact TcpLayerTopCloseArrivalInputs.close_arrival_inputs now b hRelPlus.toRel hprepTotal
        { time_wait_due_listener :=
            TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener hRelPlus.toRel hprepTotal hoffer
          time_wait_stay :=
            TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_tcpTopInvPlus hRelPlus b)
          time_wait_retransmit := fun _ _ _ sel htw => by
            obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
            exact hact.2.2.2.tw_retransmit_clear htw
          time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
          time_wait_challenge := fun _ _ _ _ _ _ inc act =>
            ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2,
              challengeCountOk l _ _ inc act.2.2.2⟩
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
                (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                  challengeCountOk L nm
                    { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
                (fun hla => absurd (hcl.symm.trans hla) (by intro h0; cases h0))
            · exact closingDue_live hprepTotal challengeCountOk closeGoInputs
                timerTickRecordInputs timerTickDeferredReceipt closingDueDeferredControl
                now b hRelPlus.toRel h3 i row hasFin sel hcl (Classical.not_not.mp hquiet)
          last_ack := fun i row hasFin sel hla => by
            by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
                row.timers.wake < seq.FAR)
            · by_cases hacked : ∀ dg src dst net bytes decoded sg,
                  TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
                  TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row decoded sg bytes
                    (TcpLayerTopCloseArriveCommon.dgCeBit dg)
                    (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now)
              · exact lastAck_fin_acked_closed_live now b hRelPlus.toRel sel hla hquiet hacked
              · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b hRelPlus.toRel sel (.inr hla) hquiet
                  (closeGoStep_of_inputs_live closeGoInputs)
                  (fun hu _ _ _ _ => by
                    obtain ⟨_, _, rows, _, _⟩ := hRelPlus.toRel.witness
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
                    have hft : HasFourTuple row.state := by rw [hla]; trivial
                    rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h | h | h | h <;>
                      exact absurd (hla.symm.trans h) (by intro h0; cases h0))
                  (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                    challengeCountOk L nm
                      { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
                  (fun _ => lastAckFinAckedLog now b i row hasFin hRelPlus.toRel sel hla)
            · exact lastAckDue_live hprepTotal challengeCountOk closeGoInputs timerTickRecordInputs
                timerTickDeferredReceipt lastAckFinAckedLog now b hRelPlus.toRel h3 i row hasFin sel hla
                (Classical.not_not.mp hquiet)
          peer_fin := fun i row sel hopen =>
            TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b hRelPlus.toRel sel hopen
              (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
              (fun _ _ _ _ hm =>
                hm.crossing_offers (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen))
              (fun L nm inc hm => ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                challengeCountOk L nm
                  { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc hm⟩)
              (fun hdue => peerFinDue_live hprepTotal timerTickRecordInputs timerTickDeferredReceipt
                peerFinDeferredControl peerFinKept now b hRelPlus.toRel h3 i row sel hopen hdue) })
    hprep
    records

#print axioms dg_ipVersion_of_addresses
#print axioms listenerTimestamp_of_rowMatchesInc
#print axioms connected_synSent_live
#print axioms arrive_synSent_synAck_bare_live
#print axioms synSentFacts_of_rowsInvPlus_live
#print axioms synRecvGoStepSyn_discharge
#print axioms synRecvProcArmTaken_of_go
#print axioms connected_synRecv_live
#print axioms challengeCount_of_rowsInvPlus_live
#print axioms connected_synRecv_live_of_rowReads
#print axioms data_kept_arm_live
#print axioms dataDue_live
#print axioms dataArrive_live
#print axioms closeGoStep_of_inputs_live
#print axioms lastAck_fin_acked_closed_live
#print axioms closingDue_live
#print axioms lastAckDue_live
#print axioms peerFinDue_live
#print axioms closeInputs_live
#print axioms closingDue_of_rowReads_live
#print axioms lastAckDue_of_rowReads_live
#print axioms dueOfferReceipt_of_tickInputs
#print axioms prepare_records_of_empty_queue_offers_at_prior
#print axioms prepare_records_of_deferred_owed_offers_at_prior
#print axioms prepare_records_of_offers_at_prior
#print axioms prepareStep_live
#print axioms prepareStep_of_offerResidual_live
#print axioms prepareStep_of_plus_live
#print axioms tcp_meets_rfc_discharged
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms tcp_meets_rfc_plus_of_close_plus
#print axioms tcp_meets_rfc_plus_of_producers
#print axioms timerTickRecordInputs_of_rowsInvPlus
#print axioms closeInputs_plus_of_rowReads_live
#print axioms tcp_meets_rfc_plus_discharged

end TcpLayerTopAssemblyDischarges
