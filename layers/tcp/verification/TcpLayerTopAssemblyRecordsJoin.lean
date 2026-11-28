import TcpLayerTopAssemblyPhase4Join
import TcpLayerTopTimersOfferRowResidual
import TcpLayerTopHandshakeSynSentEstTextProcRow
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopHandshakeArrivalRoute

/-! # Records-Aware End-to-End Assembly Join (`TcpLayerTopAssemblyRecordsJoin`)

Standalone composer module wiring the records-aware Phase-1, Phase-2, and Phase-4
producers together without modifying existing modules:

1. **Phase 4 (`prepareStep_of_offerGap_joined`, `phaseFourTimers_of_offerGap_joined`):**
   replaces `OfferRowResidual` in `TcpLayerTopAssemblyPhase4Join` with the minimal
   `TcpLayerTopTimersOfferRowResidual.OfferRowGap` via `offerRowResidual_of_gap`.
2. **Phase 1 `SYN-SENT` (`synAckTextArriveOk_records_joined`,
   `synSentRemainder_of_plus_joined`, `connected_synSent_plus_joined`):**
   eliminates `synw`, `procRow`, and `urgProcRow` via
   `TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk`, wires
   `TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus` (carrying
   `TcpTopInvPlus` across due `SYN-SENT` ticks and discharging `noFast` on resent
   SYNs via `noFast_of_syn_resent`), and reduces `tickInputs` to
   `TickRecordSoundResidual`.
3. **Phase 1 `SYN-RECEIVED` crossing (`synRecvCrossingArm_records_joined`,
   `connected_synRecv_crossing_of_routes_plus`,
   `connected_synRecv_crossing_plus_joined`):**
   replaces the opaque `synRecvAwaited` route with
   `TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing` wired directly to
   the current decoder-aware `TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of`,
   discharging `hco`, `hnc`, `hagree` (`RowReads.awaited_syns`), `hreopened`
   (`RowReads.reopened_settled`), `unsent_wnd`, `unsent_crossing`, `hchallenge`, and
   `synRecvDueTwStay` (`TcpLayerTopCloseTwStay.ce_ignored_of_stay`) from
   `TcpTopInvPlus` / `RowReads`.
4. **Full Phase-1 route and end-to-end `MeetsRfc` (`arrive_phase_one_records_joined`,
   `tcp_meets_rfc_plus_of_all_plus`, `tcp_meets_rfc_plus_joined_offerGap`,
   `tcp_meets_rfc_plus_records_joined`):**
   wires `TcpLayerTopHandshakeArrivalRoute.arrive_phase_one` (discharging
   `icmpArrive` unconditionally via `TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_impl`
   and `listenerTimestamp` via `listenerTimestamp_of_rowMatchesInc`) together with
   Phase-2 `DataArrivePlus`, Phase-3 `closeInputs_plus_of_rowReads_live`, and
   Phase-4 `prepareStep_of_offerGap_joined`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopPhases
open TcpLayerTopAssembly
open TcpLayerTopAssemblyDischarges
open TcpLayerTopAssemblyPhase4Join

set_option autoImplicit false

namespace TcpLayerTopAssemblyRecordsJoin

section Phase4OfferGap

/-- Unified `PrepareStep` composer replacing `OfferRowResidual` in
`TcpLayerTopAssemblyPhase4Join.prepareStep_of_plus_joined` with minimal
`TcpLayerTopTimersOfferRowResidual.OfferRowGap`. -/
theorem prepareStep_of_offerGap_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem laws config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowResidual.OfferRowGap row ((cs (slotRecordId i row)).getLast?)
        (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h → TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem laws config key) :
    PrepareStep mem laws config key :=
  prepareStep_of_plus_joined plusRecords tickSound originResidual noUnansweredEce idleResidual
    (by
      intro _ _ _ now _ _ rel slot
      obtain ⟨cs, hreads, hrows, _, _⟩ := rel.witness
      exact TcpLayerTopTimersOfferRowResidual.offerRowResidual_of_gap mem hrows slot
        (offerGap now rel hreads hrows slot))
    timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond

/-- Unified `Phase4Timers` composer powered by `prepareStep_of_offerGap_joined`. -/
theorem phaseFourTimers_of_offerGap_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem laws config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowResidual.OfferRowGap row ((cs (slotRecordId i row)).getLast?)
        (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h → TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem laws config key) :
    Phase4Timers mem laws config key :=
  TcpLayerTopPhases.phase_four_timers
    (prepareStep_of_offerGap_joined plusRecords tickSound originResidual noUnansweredEce
      idleResidual offerGap timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond)

end Phase4OfferGap

section HandshakeSynSentPlus

/-- `SynAckTextArriveOk` reduced to `facts` and `react` alone via
`TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk` (discharging
`synw`, `procRow`, and `urgProcRow`). -/
theorem synAckTextArriveOk_records_joined
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk facts react

/-- Records-aware `SynSentRemainder` composer wiring
`TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus`,
`TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual`,
`TcpLayerTopHandshakeSynSentDuePlus.noFast_of_syn_resent`, and
`TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk`. -/
theorem synSentRemainder_of_plus_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (tickSound : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (synSentFirstNoFast : ∀ {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn)
      (inc : Inc Msg),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (crossingExtra : TcpLayerTopHandshakeSynSentCrossingCompose.CrossingSynSentExtra)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
    TcpLayerTopHandshakeSynSentFolded.SynSentRemainder mem laws config key s l h now := by
  have rel := H.toRel
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel)
  have prepareAfterRel : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (TcpLayerTopTimersChosen.effNow s now) :=
    fun {after _} rel' pos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (TcpLayerTopTimersChosen.effNow s now) rel' pos
        (prepareTotal (TcpLayerTopTimersChosen.effNow s now) rel')
  have crossingOk : TcpLayerTopHandshakeSynSentCrossingArrive.CrossingRowOk :=
    TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of facts crossingExtra
  have textOk : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
    synAckTextArriveOk_records_joined facts react
  have inputs : TcpLayerTopHandshakeSynSentDuePlus.SynSentDuePlusInputs mem laws config key s l h now :=
    { tickInputs := fun cs slot row hR hRowsPlus hslot _ =>
        TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now rel hR hRowsPlus
          hslot (tickSound hslot)
      noFast := fun slot row hslot hss hsent => by
        obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
        have hfour : HasFourTuple row.state := by rw [hss]; trivial
        obtain ⟨inc, hlast, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows hslot hfour
        by_cases hgt : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length
        · exact TcpLayerTopHandshakeSynSentDuePlus.noFast_of_syn_resent
            (hRowsPlus.recovery hslot hlast) hss hgt
        · exact synSentFirstNoFast slot row inc hslot hss hsent hlast (Nat.le_of_not_gt hgt)
      prepareAfter := fun H' pos => prepareAfterRel H'.toRel pos
      processOwedPos := fun proto dg src dst net bytes decoded sy slot current _ H' clock
          addresses network datagram decode unicast syns admitted find selected state _ sent quiet
          process =>
        TcpLayerTopHandshakeSynSentProcess.process_after_tick prepareAfterRel pathRoom crossingOk
          facts react textOk proto dg src dst net bytes decoded sy slot current H' clock
          addresses network datagram decode unicast syns admitted find selected state sent quiet
          process
      processTakenEmptyQueue := fun proto dg src dst net bytes decoded sy slot current hempty H'
          clock addresses network datagram decode unicast syns admitted find selected state hnow
          sent quiet process =>
        TcpLayerTopHandshakeSynSentCompose.takenEmpty_of_process pathRoom crossingOk facts react
          textOk proto dg src dst net bytes decoded sy slot current hempty H' clock
          addresses network datagram decode unicast syns admitted find selected state hnow sent
          quiet process }
  exact TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus H prepare unsent inputs
    stampsOff
    (fun proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
        syns admitted find selected state sent quiet process =>
      TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process H prepare pathRoom crossingOk
        facts react textOk addresses network datagram decode unicast syns admitted find selected
        state sent quiet process)

/-- Full records-aware `SYN-SENT` Phase-1 continuation
(`TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival ... .SynSent`) powered by
`synSentRemainder_of_plus_joined`. -/
theorem connected_synSent_plus_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (tickSound : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (synSentFirstNoFast : ∀ {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn)
      (inc : Inc Msg),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (crossingExtra : TcpLayerTopHandshakeSynSentCrossingCompose.CrossingSynSentExtra)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now
      .SynSent :=
  TcpLayerTopHandshakeSynSentFolded.connected_synSent_of_remainder H.toRel
    (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H.toRel))
    (synSentRemainder_of_plus_joined H prepareTotal tickSound synSentFirstNoFast unsent pathRoom
      facts crossingExtra react stampsOff)
    stampsOff

end HandshakeSynSentPlus

section HandshakeSynRecvCrossingPlus

/-- Helper export: current decoder-aware `SynRecvCrossingArm` from
`TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs`. -/
theorem synRecvCrossingArm_records_joined
    (inputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs) :
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm :=
  TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of inputs

/-- Records-aware `SYN-RECEIVED` route dispatcher calling
`TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing` directly so awaited
simultaneous-open rows flow through `TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of`
with `hco`, `hnc`, `hagree` (`RowReads.awaited_syns`), `hreopened` (`RowReads.reopened_settled`),
`hproc`, and `hchallenge` discharged from `TcpTopInvPlus` and `rowReads`. -/
theorem connected_synRecv_crossing_of_routes_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (unsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (due : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (synRecvAwaitedAckOwedFalse : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing = .Awaited → row.incarnation.ack_owed = false)
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now
      .SynReceived := by
  have rel := H.toRel
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn_discharge
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    exact unsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state (Nat.le_of_not_gt sent)
  by_cases wake : row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  have synEq := TcpLayerArrive.ok_inj (synsRead.symm.trans syns)
  subst actualNet actualBytes actualSy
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
    TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by
    rw [ceInput]
    exact TcpLayerArrive.ok_inj (ceSpec.symm.trans ceRead)
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hreopened : row.reopen.from_tw = true → row.incarnation.send_cold.crossing ≠ .Awaited := by
    obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
    obtain ⟨inc0, hlast0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
    exact (hRowsPlus.reads selected hlast0).reopened_settled state
  exact TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing now proto dg src dst net bytes
    sy ce input decoded slot row rel network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute prepare sent
    (fun _ _ _ _ _ hm => hm.crossing_offers four)
    (fun hnotAw inc hm hpassive =>
      (rowReads l (slotRecordId slot row) row inc four hm).crossing_taken state hpassive hnotAw)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo)
    (fun haw inc hm hpassive =>
      (rowReads l (slotRecordId slot row) row inc four hm).awaited_syns state hpassive haw)
    (synRecvAwaitedAckOwedFalse slot row selected state)
    hreopened
    (fun _ => generalKeepsAwaited)
    (fun _ => synRecvCrossingArm_records_joined crossingInputs)
    (fun inc hm =>
      ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
        ((rowReads l (slotRecordId slot row) row inc four hm).challenge_sync four).2
          config.receive_bytes key⟩)

/-- Full records-aware `SYN-RECEIVED` Phase-1 continuation
(`TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival ... .SynReceived`),
wiring `connected_synRecv_crossing_of_routes_plus` with `unsent_route` (discharged
directly from `H : TcpTopInvPlus`), `arrive_synRecv_due_sent` (discharging `tickInputs`
via `TickRecordSoundResidual`, `twStay` via `TcpLayerTopCloseTwStay.ce_ignored_of_stay`,
and `twChallenge`/`hco`/`hnc`/`hchallenge`/`hprocTaken`), and current decoder-aware
`SynRecvCrossingStepInputs`. -/
theorem connected_synRecv_crossing_plus_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (plusRows : ∀ {cs : Nat → List (Inc Msg)},
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (tickSound : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (synRecvUnsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h
      now (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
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
    (synRecvDueTwTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      {slot : Usize} {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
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
    (synRecvAwaitedAckOwedFalse : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing = .Awaited → row.incarnation.ack_owed = false)
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now
      .SynReceived := by
  have rel := H.toRel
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
            TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now rel
              reads (plusRows reads) slotSome (tickSound slotSome)
          twStay := fun _ hact htw hstay =>
            have four : HasFourTuple _ := by rw [htw]; trivial
            { probes_idle_off := fun _ _ => (rowReads _ _ _ _ four hact.2.2.2).tw_probes_zero htw
              ce_ignored := fun unmarked _ echo =>
                TcpLayerTopCloseTwStay.ce_ignored_of_stay hact htw hstay
                  ((rowReads _ _ _ _ four hact.2.2.2).ecn_off_quiet four) unmarked echo
              zero_window_ack := fun process outside _ => hstay.ack_owed_outside process outside
              ece_ecn_off := fun _ off => (rowReads _ _ _ _ four hact.2.2.2).ecn_off_quiet four off }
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
  have hunsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) :=
    TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route rel hprep hdue
      (fun at_ row selected state hmax => by
        obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
        have four : HasFourTuple row.state := by rw [state]; trivial
        obtain ⟨inc, hlast, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
        have hr := hRowsPlus.reads selected hlast
        exact ⟨hr.unsent_wnd state hmax, hr.unsent_crossing state hmax⟩)
      (fun at_ row _ hsr inc hm => by
        have four : HasFourTuple row.state := by rw [hsr]; trivial
        exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
          ((rowReads l (slotRecordId at_ row) row inc four hm).challenge_sync four).2
            config.receive_bytes key⟩)
  exact connected_synRecv_crossing_of_routes_plus H hprep rowReads hunsent hdue
    synRecvAwaitedAckOwedFalse generalKeepsAwaited crossingInputs synRecvGoInputs

end HandshakeSynRecvCrossingPlus

section FullRecordsJoin

/-- Full records-aware Phase-1 arrival handler wiring
`TcpLayerTopHandshakeArrivalRoute.arrive_phase_one` (which calls
`TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_impl` directly on `TcpTopInvPlus`),
`listenerTimestamp_of_rowMatchesInc`, `connected_synSent_plus_joined`, and
`connected_synRecv_crossing_plus_joined`. Eliminates both `icmpArrive` and
`handshakeTransport` completely. -/
theorem arrive_phase_one_records_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (prepareTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (synSentFirstNoFast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (synSentUnsent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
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
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (crossingExtra : TcpLayerTopHandshakeSynSentCrossingCompose.CrossingSynSentExtra)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (synRecvUnsentDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
        (fun row => row.send.max.val ≤ row.send.iss.val ∧
          (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvDueTwNoRoom : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      TcpTopRel mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem laws config key after l' h (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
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
    (synRecvDueAwaitedTaken : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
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
    (synRecvAwaitedAckOwedFalse : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (at_ : Usize) (row : conn.Conn Bf Rn),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing = .Awaited → row.incarnation.ack_owed = false)
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
      IsPhase1Arrival mem s b →
      ArriveObl mem laws config key s l h now b :=
  fun now b H phase =>
    TcpLayerTopHandshakeArrivalRoute.arrive_phase_one now b H phase
      (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        now H.toRel pos (prepareTotal now H.toRel))
      (listenerTimestamp_of_rowMatchesInc H.toRel)
      (connected_synSent_plus_joined now H prepareTotal (fun slot => tickSound now H.toRel slot)
        (fun slot row inc hslot hss hsent hlast hle =>
          synSentFirstNoFast slot row inc H hslot hss hsent hlast hle)
        (synSentUnsent now H) pathRoom facts crossingExtra react
        (TcpLayerTopHandshakeSynSentProcess.synSentStampsOff_of_records facts
          fun rel reads _ => (plusRecords rel reads).2))
      (connected_synRecv_crossing_plus_joined now H (fun reads => plusRecords H.toRel reads)
        prepareTotal rowReads
        (fun slot => tickSound now H.toRel slot)
        (synRecvUnsentDue now H)
        (fun rel' target htw hne hnoRoom => synRecvDueTwNoRoom now H rel' target htw hne hnoRoom)
        (fun hempty rel' target htw hdue hret hut =>
          synRecvDueTwTakenEmptyQueue now H hempty rel' target htw hdue hret hut)
        (fun rel' hclk => synRecvDueAwaitedTaken now H rel' hclk)
        (fun at_ row hslot hsr haw => synRecvAwaitedAckOwedFalse at_ row H hslot hsr haw)
        generalKeepsAwaited crossingInputs synRecvGoInputs)

/-- Thread `TcpLayerTopRowsInvPlus.TcpTopInvPlus` directly into Phase 1, Phase 2, and
Phase 3 of `MeetsRfc` simultaneously. -/
theorem tcp_meets_rfc_plus_of_all_plus {M Bf Rn Rw Ow : Type}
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
    (phase1Plus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase1Arrival mem s b →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataArrivePlus : TcpLayerTopDataArriveQuietInputs.DataArrivePlus mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
            · exact dataArrivePlus now (.Upward u) hRel h2
            · by_cases h3 : IsPhase3Arrival mem s (.Upward u)
              · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now (.Upward u) hRel.toRel h3
                  (closeInputsPlus now (.Upward u) hRel h3)
              · exact phase1Plus now (.Upward u) hRel ⟨h2, h3⟩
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

/-- Direct drop-in upgrade of `TcpLayerTopAssemblyPhase4Join.tcp_meets_rfc_plus_joined_dataPlus`
substituting `TcpLayerTopTimersOfferRowResidual.OfferRowGap` for `OfferRowResidual`. -/
theorem tcp_meets_rfc_plus_joined_offerGap {M Bf Rn Rw Ow : Type}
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
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow s now).val ∧
        row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataQuietResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual)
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
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowResidual.OfferRowGap row ((cs (slotRecordId i row)).getLast?)
        (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
  tcp_meets_rfc_plus_joined_dataPlus mem hBuf hRuns hRows hOwed config arenas key s₀ start
    icmpArrive handshakeTransport rowReads dataDuePlus dataQuietResidual closeGoInputs
    peerFinGoInputs closingDueDeferredControl peerFinDeferredControl plusRecords tickSound
    originResidual noUnansweredEce idleResidual
    (by
      intro _ _ _ now _ _ rel slot
      obtain ⟨cs, hreads, hrows, _, _⟩ := rel.witness
      exact TcpLayerTopTimersOfferRowResidual.offerRowResidual_of_gap mem hrows slot
        (offerGap now rel hreads hrows slot))
    timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond records

/-- **End-to-end records-aware `MeetsRfc` join (`tcp_meets_rfc_plus_records_joined`):**
wires ALL landed Phase-1, Phase-2, Phase-3, and Phase-4 records-aware producers together
into a single `MeetsRfc` theorem:
- **Phase 1:** `TcpLayerTopHandshakeArrivalRoute.arrive_phase_one` (discharging
  `icmpArrive` unconditionally via `TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_impl`
  and `listenerTimestamp` via `listenerTimestamp_of_rowMatchesInc`),
  `TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus` +
  `TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk` (eliminating `synw`,
  `procRow`, and `urgProcRow`), and `TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing`
  + current decoder-aware `TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of`
  + `RowReads` (`awaited_syns`, `reopened_settled`, `crossing_taken`, `unsent_wnd`,
  `unsent_crossing`, `challenge_sync`, `tw_probes_zero`, `ecn_off_quiet`).
- **Phase 2:** `TcpLayerTopDataArriveQuietInputs.dataArrive_plus_of_due_and_residual`
  (`dataDuePlus` + `DataQuietGoResidual`).
- **Phase 3:** `closeInputs_plus_of_rowReads_live`.
- **Phase 4:** `prepareStep_of_offerGap_joined` (replacing `OfferRowResidual` with
  minimal `OfferRowGap` alongside `TickRecordSoundResidual`, `DeferredOriginResidual`,
  `NoUnansweredOneSmssEce`, `IdleRestartPlusResidual`, `RowEmitResidual`,
  `HostLinkMtuZero`, and `TimerRowUnsentCond`). -/
theorem tcp_meets_rfc_plus_records_joined {M Bf Rn Rw Ow : Type}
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
    -- Shared row-reads lift
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    -- Phase 1 (`SYN-SENT` & `SYN-RECEIVED` crossing leaves; ICMP & Listen 100% discharged)
    (synSentFirstNoFast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (synSentUnsent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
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
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (crossingExtra : TcpLayerTopHandshakeSynSentCrossingCompose.CrossingSynSentExtra)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (synRecvUnsentDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
        s l h now (fun row => row.send.max.val ≤ row.send.iss.val ∧
          (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvDueTwNoRoom : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h
        (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (TcpLayerTopTimersChosen.effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
        after l' h (TcpLayerTopTimersChosen.effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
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
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
          after l' h (TcpLayerTopTimersChosen.effNow s now) (.Upward (.Transport proto dg)))
    (synRecvAwaitedAckOwedFalse : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (at_ : Usize) (row : conn.Conn Bf Rn),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing = .Awaited → row.incarnation.ack_owed = false)
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    -- Phase 2 (`TcpTopInvPlus` data path)
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow s now).val ∧
        row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataQuietResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual)
    -- Phase 3 (close path)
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
    -- Phase 4 (`OfferRowGap` + all records-aware timer residuals)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowResidual.OfferRowGap row ((cs (slotRecordId i row)).getLast?)
        (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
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
  let plusRec := fun {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_ : RowsInv mem laws config key s cs l) => (plusRecords rel reads).2
  have hprep : PrepareStep mem laws config key :=
    prepareStep_of_offerGap_joined plusRec tickSound originResidual noUnansweredEce idleResidual
      offerGap timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond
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
    exact TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now rel reads
      (plusRecords rel reads) slot (tickSound now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    TcpLayerTopTimersTickResidual.tickDeferredReceipt_of_plus_residual mem plusRec originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRec noUnansweredEce)
  exact tcp_meets_rfc_plus_of_all_plus mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    (arrive_phase_one_records_joined plusRecords hprepTotal rowReads tickSound synSentFirstNoFast
      synSentUnsent pathRoom facts crossingExtra react synRecvUnsentDue synRecvDueTwNoRoom
      synRecvDueTwTakenEmptyQueue synRecvDueAwaitedTaken synRecvAwaitedAckOwedFalse
      generalKeepsAwaited crossingInputs synRecvGoInputs)
    (TcpLayerTopDataArriveQuietInputs.dataArrive_plus_of_due_and_residual dataDuePlus
      dataQuietResidual)
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprep
    records

end FullRecordsJoin

#print axioms prepareStep_of_offerGap_joined
#print axioms phaseFourTimers_of_offerGap_joined
#print axioms synAckTextArriveOk_records_joined
#print axioms synSentRemainder_of_plus_joined
#print axioms connected_synSent_plus_joined
#print axioms synRecvCrossingArm_records_joined
#print axioms connected_synRecv_crossing_of_routes_plus
#print axioms connected_synRecv_crossing_plus_joined
#print axioms arrive_phase_one_records_joined
#print axioms tcp_meets_rfc_plus_of_all_plus
#print axioms tcp_meets_rfc_plus_joined_offerGap
#print axioms tcp_meets_rfc_plus_records_joined

end TcpLayerTopAssemblyRecordsJoin
