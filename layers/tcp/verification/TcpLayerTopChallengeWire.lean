import TcpLayerTopRowsInvPlusKit
import TcpLayerTopCloseTwFacts
import TcpLayerTopCloseArriveClosingDueSurvive
import TcpLayerTopHandshakeSynRecvDue
import TcpLayerTopAssemblyDischarges

/-! # RFC 5961 Challenge-ACK & `RowReads` Consumer Wiring (`TcpLayerTopChallengeWire`)

Connects `TcpLayerTopRowReads.RowReads` (`challenge_sync`, `tw_probes_zero`,
`ecn_off_quiet`, `crossing_taken`), `TcpLayerTopChallengeCount.challengeCountSince`,
`TcpLayerTopCloseTwFacts`, and `TcpLayerTopRowsInvPlus` (`RecordsInv`,
`RowsInvPlus`, `TcpTopInvPlus`) to every Phase 1 and Phase 3 consumer carrying
an open `challengeCountOk`, `challenge`, `hchallenge`, `twChallenge`, or
`time_wait_challenge` obligation:

1. **Core `RowReads` / `RecordsInv` / `RowsInvPlus` / `TcpTopInvPlus` readback:**
   - `challengeCount_of_rowReads`, `challengeWindow_le_now_of_rowReads`,
     `challengeTriple_of_rowReads`, `challengeTriple_bumped_of_rowReads`.
   - `rowReads_of_now_bump`, `rowReads_of_recordsInv`, `rowReads_of_rowsInvPlus`,
     `rowReads_of_activeRowInc`, `rowReads_of_rowsInvPlus_active`.
   - `challengeCount_of_recordsInv`, `challengeCount_of_rowsInvPlus`,
     `challengeTriple_of_recordsInv`, `challengeTriple_of_rowsInvPlus`,
     `challengeTriple_of_activeRowInc`, `challengeTriple_of_rowsInvPlus_active`,
     `challengeTriple_bumped_of_recordsInv`, `challengeTriple_bumped_of_rowsInvPlus`.
   - `crossingTaken_of_rowReads`, `crossingTaken_of_recordsInv`,
     `crossingTaken_of_rowsInvPlus`.
   - `RowReadsFour`, `RowReadsAll`, `rowReadsAll_iff_rowReadsFour` (via
     `RowReads.of_not_four`), `ChallengeCountFour`,
     `challengeCountFour_of_rowReads`, `challengeCountFour_of_rowReadsAll`.
2. **Phase 3 TIME-WAIT (`TcpLayerTopCloseArrivalRoute`, `TcpLayerTopCloseArrivalInputs`,
   `TcpLayerTopCloseTwFacts`):**
   - `twRowFacts_of_recordsInv`, `twRowFacts_of_rowsInvPlus`,
     `twRowFacts_of_tcpTopInvPlus`.
   - `time_wait_challenge_of_rowReads`, `time_wait_challenge_of_rowReadsFour`,
     `time_wait_challenge_of_challengeCountFour`,
     `time_wait_challenge_of_recordsInv`, `time_wait_challenge_of_rowsInvPlus`.
3. **Phase 3 `Closing` & `LastAck` quiet and due-survival (`TcpLayerTopCloseArriveClosingGo`,
   `TcpLayerTopCloseArriveClosingArms`, `TcpLayerTopCloseArriveClosingDueSurvive`):**
   - `close_quiet_challenge_of_rowReads`, `close_quiet_of_rowReads`,
     `closing_quiet_of_rowReads`, `lastAck_quiet_of_rowReads`.
   - `close_arrival_quiet_of_rowReads`, `closing_arrival_quiet_of_rowReads`,
     `lastAck_arrival_quiet_of_rowReads`,
     `close_arrival_quiet_of_challengeCountFour`,
     `closing_arrival_quiet_of_challengeCountFour`,
     `lastAck_arrival_quiet_of_challengeCountFour`.
   - `close_arrival_due_challenge_of_rowReads`, `close_arrival_due_of_rowReads`,
     `close_arrival_due_full_of_rowReads`,
     `closingDueSurvive_of_rowReads`, `closingDueSurvive_of_challengeCountFour`,
     `lastAckDueSurvive_of_rowReads`, `lastAckDueSurvive_of_challengeCountFour`.
4. **Phase 3 `peerFin` (`TcpLayerTopCloseArrivePeerFin`):**
   - `peerFin_challenge_of_rowReads`, `peerFin_arrival_quiet_of_rowReads`,
     `peerFin_arrival_of_rowReads`, `peerFin_arrival_of_challengeCountFour`.
5. **Phase 1 `SynRecv` (`TcpLayerTopHandshakeSynRecvDispatch`,
   `TcpLayerTopHandshakeSynRecvConnected`, `TcpLayerTopHandshakeSynRecvDue`):**
   - `synRecv_hchallenge_of_rowReads`, `synRecv_hchallenge_of_rowsInvPlus`,
     `synRecv_hnc_of_rowReads`, `synRecv_hnc_of_rowsInvPlus`.
   - `synRecv_dispatch_of_rowReads`, `synRecv_dispatch_of_rowsInvPlus`,
     `synRecv_dispatch_of_tcpTopInvPlus` (unconditionally discharging both
     `hchallenge` and `hnc` from `TcpTopInvPlus`).
   - `connected_synRecv_of_routes_of_rowReads`,
     `connected_synRecv_of_routes_of_tcpTopInvPlus` (unconditionally discharging
     both `hchallenge` and `hnc` from `TcpTopInvPlus`).
   - `synRecvDue_twChallenge_of_rowReads`,
     `synRecvDue_twChallenge_of_challengeCountFour`,
     `synRecvDue_twChallenge_of_recordsInv`,
     `synRecvDue_twChallenge_of_rowsInvPlus`,
     `synRecvDue_hchallenge_of_rowReads`,
     `synRecvDue_hchallenge_of_challengeCountFour`,
     `synRecvDue_hchallenge_of_recordsInv`,
     `synRecvDue_hchallenge_of_rowsInvPlus`,
     `synRecvDue_hnc_of_rowReads`, `synRecvDue_hnc_of_recordsInv`,
     `synRecvDue_hnc_of_rowsInvPlus`.
6. **`TcpLayerTopAssemblyDischarges` drop-in adapters:**
   - `connected_synRecv_live_of_rowReads`,
     `connected_synRecv_live_of_challengeCountFour`.
   - `closeInputs_live_of_rowReads`,
     `closeInputs_live_of_challengeCountFour`,
     `closeInputs_plus_of_rowReads`,
     `closeInputs_plus_of_challengeCountFour`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopCloseArrivalRoute (SelectedCloseArrival TimeWaitArrivalDue CloseArrivalInputs)
open TcpLayerTopCloseArrivalInputs (PrepareTotal CloseArrivalLeaves)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival)
open TcpLayerTopCloseArriveCommon (dgCeBit dgArrival)
open TcpLayerTopHandshakeArriveBase (netOf netSwap received_swap)
open TcpLayerTopHandshakeSynRecvFront (arrOf)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopHandshakeSynRecvDispatchProc (SynRecvProcArm)
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue (SynRecvDueInputs SynRecvProcArmTaken)
open TcpLayerTopTimersChosen (effNow)
open TcpLayerTopTimersTickTake (TickRun)

set_option autoImplicit false

namespace TcpLayerTopChallengeWire

/-! ## 1. Core `RowReads`, `RecordsInv`, and `RowsInvPlus` challenge-ACK readback -/

section CoreReadback

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Every `IsOpenDataState` row has a four-tuple. -/
theorem hasFourTuple_of_openDataState {st : conn.State} (h : IsOpenDataState st) :
    HasFourTuple st :=
  TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple h

/-- Every `.Closing` or `.LastAck` row has a four-tuple. -/
theorem hasFourTuple_of_closingOrLastAck {st : conn.State}
    (h : st = .Closing ∨ st = .LastAck) : HasFourTuple st := by
  rcases h with h0 | h0 <;> rw [h0] <;> trivial

/-- Extract the RFC 5961 challenge window count bound from `RowReads` on any
four-tuple row. -/
theorem challengeCount_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (reads : RowReads row inc) (four : HasFourTuple row.state) :
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  (reads.challenge_sync four).2 rb key

/-- Extract the RFC 5961 challenge window timestamp bound `window_ms ≤ now` from
`RowReads` on any four-tuple row. -/
theorem challengeWindow_le_now_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads row inc) (four : HasFourTuple row.state) :
    row.incarnation.challenge.window_ms.val ≤ row.now.val :=
  (reads.challenge_sync four).1

/-- Full 3-conjunct challenge-ACK triple (`challenge_limit`, `challenge_interval_ms`,
and `challenge.count ≤ challengeCountSince`) from `RowMatchesInc` and `RowReads`. -/
theorem challengeTriple_of_rowReads
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {L : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc lwB lwE L nm row inc)
    (reads : RowReads row inc) (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    challengeCount_of_rowReads rb key reads four⟩

/-- Full 3-conjunct challenge-ACK triple when `RowMatchesInc` is on a clock-bumped
row `{ row with now := now' }` and `RowReads` is on `row` (since `{ row with now := now' }`
keeps `row.settings`, `row.state`, and `row.incarnation.challenge`). -/
theorem challengeTriple_bumped_of_rowReads
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {L : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {now' : U64} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc lwB lwE L nm { row with now := now' } inc)
    (reads : RowReads row inc) (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    challengeCount_of_rowReads rb key reads four⟩

/-- Moving a row's clock forward preserves `RowReads` against the same incarnation. -/
theorem rowReads_of_now_bump {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (reads : RowReads row inc) (hle : row.now.val ≤ now'.val) :
    RowReads { row with now := now' } inc :=
  reads.of_same rfl rfl rfl rfl rfl rfl hle rfl rfl [] (List.append_nil _).symm id
    (fun old st => TcpLayerTopRowReads.synSent_of_same old rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl hle rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl) rfl rfl st)
    id id id id id id id id
    (fun old => TcpLayerTopRowReads.awaitedFresh_of_same old rfl rfl rfl rfl rfl rfl rfl rfl rfl hle rfl
      (fun _ => rfl) rfl rfl)
    id

/-- Extract `RowReads row inc` from `RecordsInv` for an occupied slot and its
last incarnation. -/
theorem rowReads_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs) (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowReads row inc :=
  ((hrec i row slot).last inc last).2.1

/-- Extract `RowReads row inc` from `RowsInvPlus` for an occupied slot and its
last incarnation. -/
theorem rowReads_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowReads row inc :=
  rowsPlus.reads slot last

/-- Extract `RowReads row inc` from `RecordsInv` and `ActiveRowInc`. -/
theorem rowReads_of_activeRowInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs)
    (act : ActiveRowInc mem laws s cs l i row inc) :
    RowReads row inc :=
  rowReads_of_recordsInv hrec act.1 act.2.2.1

/-- Extract `RowReads row inc` from `RowsInvPlus` and `ActiveRowInc`. -/
theorem rowReads_of_rowsInvPlus_active {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (act : ActiveRowInc mem laws s cs l i row inc) :
    RowReads row inc :=
  rowsPlus.reads act.1 act.2.2.1

/-- Extract the challenge count bound from `RecordsInv` on a four-tuple slot. -/
theorem challengeCount_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeCount_of_rowReads config.receive_bytes key
    (rowReads_of_recordsInv hrec slot last) four

/-- Extract the challenge count bound from `RowsInvPlus` on a four-tuple slot. -/
theorem challengeCount_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeCount_of_rowReads config.receive_bytes key
    (rowsPlus.reads slot last) four

/-- Extract the full 3-conjunct challenge triple from `RecordsInv`, `SlotSome`,
`getLast? = some inc`, and `RowMatchesInc`. -/
theorem challengeTriple_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {L : List (CallsEv Msg)} {nm : Nat} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_rowReads config.receive_bytes key hm
    (rowReads_of_recordsInv hrec slot last) four

/-- Extract the full 3-conjunct challenge triple from `RowsInvPlus`, `SlotSome`,
`getLast? = some inc`, and `RowMatchesInc` (or from `rowsPlus.rows.slot_wf` automatically). -/
theorem challengeTriple_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
  obtain ⟨inc0, last0, hm0, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus.1 slot four
  rw [last] at last0
  obtain rfl := Option.some.inj last0
  exact challengeTriple_of_rowReads config.receive_bytes key hm0
    (rowsPlus.reads slot last) four

/-- Extract the full 3-conjunct challenge triple from `RecordsInv` and `ActiveRowInc`. -/
theorem challengeTriple_of_activeRowInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs)
    (act : ActiveRowInc mem laws s cs l i row inc)
    (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_recordsInv hrec act.1 four act.2.2.1 act.2.2.2

/-- Extract the full 3-conjunct challenge triple from `RowsInvPlus` and `ActiveRowInc`. -/
theorem challengeTriple_of_rowsInvPlus_active {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (act : ActiveRowInc mem laws s cs l i row inc)
    (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_activeRowInc rowsPlus.2 act four

/-- Extract the full 3-conjunct challenge triple for a clock-bumped row
`{ row with now := now' }` from `RecordsInv` on the pre-bump host `s`. -/
theorem challengeTriple_bumped_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {L : List (CallsEv Msg)} {nm : Nat} {i : Usize} {row : conn.Conn Bf Rn}
    {now' : U64} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := now' } inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeTriple_bumped_of_rowReads config.receive_bytes key hm
    (rowReads_of_recordsInv hrec slot last) four

/-- Extract the full 3-conjunct challenge triple for a clock-bumped row
`{ row with now := now' }` from `RowsInvPlus` on the pre-bump host `s`. -/
theorem challengeTriple_bumped_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l L : List (CallsEv Msg)} {nm : Nat} {i : Usize} {row : conn.Conn Bf Rn}
    {now' : U64} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := now' } inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  challengeTriple_bumped_of_recordsInv rowsPlus.2 slot four last hm

/-- Extract `CrossingTaken` (`(peerSyns inc.proto).any (·.isSynAck) = true`) from
`RowReads` on an active `SynReceived` row with `crossing ≠ .Awaited`. -/
theorem crossingTaken_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads row inc) (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  reads.crossing_taken hsr hpassive hawaited

/-- Extract `CrossingTaken` from `RecordsInv` on an active `SynReceived` slot. -/
theorem crossingTaken_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs) (slot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowReads (rowReads_of_recordsInv hrec slot last) hsr hawaited hpassive

/-- Extract `CrossingTaken` from `RowsInvPlus` on an active `SynReceived` slot. -/
theorem crossingTaken_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (slot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_recordsInv rowsPlus.2 slot hsr hawaited last hpassive

/-- `RowReads` for every four-tuple row and matched incarnation. -/
def RowReadsFour (laws : TcpStorageLaws mem) : Prop :=
  ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
    HasFourTuple row.state →
    RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc → RowReads row inc

/-- `RowReads` for every row and matched incarnation. -/
def RowReadsAll (laws : TcpStorageLaws mem) : Prop :=
  ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
    RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc → RowReads row inc

/-- Because `RowReads.of_not_four` holds unconditionally whenever `¬ HasFourTuple row.state`,
`RowReadsFour laws` and `RowReadsAll laws` are equivalent. -/
theorem rowReadsAll_of_rowReadsFour (h : RowReadsFour laws) : RowReadsAll laws := by
  intro L nm row inc hm
  by_cases h4 : HasFourTuple row.state
  · exact h L nm row inc h4 hm
  · exact RowReads.of_not_four h4

theorem rowReadsFour_of_rowReadsAll (h : RowReadsAll laws) : RowReadsFour laws :=
  fun L nm row inc _ hm => h L nm row inc hm

theorem rowReadsAll_iff_rowReadsFour : RowReadsAll laws ↔ RowReadsFour laws :=
  ⟨rowReadsFour_of_rowReadsAll, rowReadsAll_of_rowReadsFour⟩

/-- Four-tuple RFC 5961 challenge window count bound (`RowReads.challenge_sync`
projected to `config.receive_bytes` and `key`). -/
def ChallengeCountFour (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop :=
  ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
    HasFourTuple row.state →
    RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val

/-- `RowReadsFour` immediately yields `ChallengeCountFour` via `RowReads.challenge_sync`. -/
theorem challengeCountFour_of_rowReads (reads : RowReadsFour laws) :
    ChallengeCountFour laws config key :=
  fun L nm row inc four hm =>
    challengeCount_of_rowReads config.receive_bytes key (reads L nm row inc four hm) four

/-- `RowReadsAll` immediately yields `ChallengeCountFour` via `RowReads.challenge_sync`. -/
theorem challengeCountFour_of_rowReadsAll (reads : RowReadsAll laws) :
    ChallengeCountFour laws config key :=
  challengeCountFour_of_rowReads (rowReadsFour_of_rowReadsAll reads)

/-- Any unguarded `challengeCountOk` hypothesis implies `ChallengeCountFour`. -/
theorem challengeCountFour_of_challengeCountOk
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤
        challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val) :
    ChallengeCountFour laws config key :=
  fun L nm row inc _ hm => challengeCountOk L nm row inc hm

end CoreReadback

/-! ## 2. Phase 3 TIME-WAIT (`TwRowFacts` and `time_wait_challenge`) discharges -/

section TimeWaitDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharge `TcpLayerTopCloseTwStay.TwRowFacts` from `RowsInv` and `RecordsInv`
on `(s, cs, l)`. -/
theorem twRowFacts_of_recordsInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l)
    (records : RecordsInv laws s cs) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b where
  idle_off_probes i row _ sel htw _ := by
    obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨inc0, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hact.1 four
    exact (rowReads_of_recordsInv records hact.1 last0).tw_probes_zero htw
  ecn_off_quiet i row _ sel htw := by
    obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨inc0, last0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hact.1 four
    exact (rowReads_of_recordsInv records hact.1 last0).ecn_off_quiet four

/-- Discharge `TcpLayerTopCloseTwStay.TwRowFacts` from `RowsInvPlus`. -/
theorem twRowFacts_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rowsPlus : RowsInvPlus mem laws config key s cs l) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b :=
  twRowFacts_of_recordsInv rowsPlus.1 rowsPlus.2 b

/-- Discharge `TcpLayerTopCloseTwStay.TwRowFacts` from `TcpTopInvPlus`. -/
theorem twRowFacts_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopInvPlus mem laws config key s l h) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b where
  idle_off_probes i row hasFin sel htw hOff := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    exact (twRowFacts_of_rowsInvPlus rowsPlus b).idle_off_probes i row hasFin sel htw hOff
  ecn_off_quiet i row hasFin sel htw hOff := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    exact (twRowFacts_of_rowsInvPlus rowsPlus b).ecn_off_quiet i row hasFin sel htw hOff

/-- Discharge `TcpLayerTopCloseTwStay.TwRowFacts` from `RowReadsFour`. -/
theorem twRowFacts_of_rowReadsFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (reads : RowReadsFour laws) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b :=
  TcpLayerTopCloseTwFacts.twRowFacts_of_rowReads
    (fun _ row _ inc act => (rowReadsAll_of_rowReadsFour reads) l _ row inc act.2.2.2)

/-- Discharge `CloseArrivalInputs.time_wait_challenge` /
`CloseArrivalLeaves.time_wait_challenge` from per-active-row `RowReads`. -/
theorem time_wait_challenge_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {b : Bl}
    (reads : ∀ i row cs inc, ActiveRowInc mem laws s cs l i row inc → RowReads row inc) :
    ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val :=
  TcpLayerTopCloseTwFacts.time_wait_challenge_of_rowReads reads

/-- Discharge `CloseArrivalInputs.time_wait_challenge` /
`CloseArrivalLeaves.time_wait_challenge` from `ChallengeCountFour`. -/
theorem time_wait_challenge_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {b : Bl}
    (hcnt : ChallengeCountFour laws config key) :
    ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val := by
  intro i row _ _ htw _ inc act
  have four : HasFourTuple row.state := by rw [htw]; trivial
  exact ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2,
    hcnt l (slotRecordId i row) row inc four act.2.2.2⟩

/-- Discharge `CloseArrivalInputs.time_wait_challenge` /
`CloseArrivalLeaves.time_wait_challenge` from `RowReadsFour`. -/
theorem time_wait_challenge_of_rowReadsFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {b : Bl}
    (reads : RowReadsFour laws) :
    ∀ i row hasFin, SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
        row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
        row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
        row.incarnation.challenge.count.val ≤ challengeCountSince
          (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
          row.incarnation.challenge.window_ms.val :=
  time_wait_challenge_of_challengeCountFour (challengeCountFour_of_rowReads reads)

/-- Discharge `time_wait_challenge` on any witness `cs` carrying `RecordsInv laws s cs`. -/
theorem time_wait_challenge_of_recordsInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv laws s cs)
    (state : row.state = .TimeWait)
    (act : ActiveRowInc mem laws s cs l i row inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_activeRowInc hrec act (by rw [state]; trivial)

/-- Discharge `time_wait_challenge` on any witness `cs` carrying `RowsInvPlus`. -/
theorem time_wait_challenge_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (state : row.state = .TimeWait)
    (act : ActiveRowInc mem laws s cs l i row inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      row.incarnation.challenge.window_ms.val :=
  time_wait_challenge_of_recordsInv rowsPlus.2 state act

end TimeWaitDischarges

/-! ## 3. Phase 3 `Closing` & `LastAck` quiet and due-survival discharges -/

section ClosingLastAckDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharge the `challenge` callback of `close_quiet` / `close_arrival_quiet`
from `ChallengeCountFour` using `state : row.state = .Closing ∨ row.state = .LastAck`. -/
theorem close_quiet_challenge_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (hcnt : ChallengeCountFour laws config key) :
    ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
  intro L nm inc hm
  have four : HasFourTuple ({ row with now := arrivalClock s now } : conn.Conn Bf Rn).state :=
    hasFourTuple_of_closingOrLastAck state
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    hcnt L nm { row with now := arrivalClock s now } inc four hm⟩

/-- Discharge the `challenge` callback of `close_quiet` / `close_arrival_quiet`
from `RowReadsFour`. -/
theorem close_quiet_challenge_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (reads : RowReadsFour laws) :
    ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  close_quiet_challenge_of_challengeCountFour now state (challengeCountFour_of_rowReads reads)

/-- `TcpLayerTopCloseArriveClosingGo.close_quiet` with `challenge` discharged from
`RowReadsFour`. -/
theorem close_quiet_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (reads : RowReadsFour laws)
    (returns : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
        TcpLayerTopCloseArriveClosingGo.CloseRun mem row decoded sg bytes (dgCeBit dg)
          (arrivalClock s now) reply final)
    (reset : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true → ArriveObl mem laws config key s l h now b)
    (nonGo : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      ∀ (step : arrive.Step) (c2 : conn.Conn Bf Rn),
        TcpLayerTopCloseArriveClosingGo.CloseAck mem row decoded sg (dgCeBit dg)
          (arrivalClock s now) step c2 → step ≠ .Go →
        ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArriveClosingGo.close_quiet now b rel selected state quiet go offers
    (close_quiet_challenge_of_rowReads now state reads) returns reset nonGo

/-- `TcpLayerTopCloseArriveClosingArms.close_arrival_quiet` with `challenge`
discharged from `ChallengeCountFour`. -/
theorem close_arrival_quiet_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (hcnt : ChallengeCountFour laws config key)
    (log : row.state = .LastAck → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b rel selected state quiet go offers
    (close_quiet_challenge_of_challengeCountFour now state hcnt) log

/-- `TcpLayerTopCloseArriveClosingArms.close_arrival_quiet` with `challenge`
discharged from `RowReadsFour`. -/
theorem close_arrival_quiet_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (reads : RowReadsFour laws)
    (log : row.state = .LastAck → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  close_arrival_quiet_of_challengeCountFour now b rel selected state quiet go offers
    (challengeCountFour_of_rowReads reads) log

/-- `TcpLayerTopCloseArriveClosingArms.closing_arrival_quiet` with `challenge`
discharged from `ChallengeCountFour`. -/
theorem closing_arrival_quiet_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (hcnt : ChallengeCountFour laws config key) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArriveClosingArms.closing_arrival_quiet now b rel selected state quiet go offers
    (close_quiet_challenge_of_challengeCountFour now (.inl state) hcnt)

/-- `TcpLayerTopCloseArriveClosingArms.closing_arrival_quiet` with `challenge`
discharged from `RowReadsFour`. -/
theorem closing_arrival_quiet_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (reads : RowReadsFour laws) :
    ArriveObl mem laws config key s l h now b :=
  closing_arrival_quiet_of_challengeCountFour now b rel selected state quiet go offers
    (challengeCountFour_of_rowReads reads)

/-- Quiet `LastAck` arrival (`close_arrival_quiet` specialized to `row.state = .LastAck`
with `offers` discharged via `RowsInv.syn_una_iss_sync` and `challenge` discharged
from `ChallengeCountFour`). -/
theorem lastAck_arrival_quiet_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (hcnt : ChallengeCountFour laws config key)
    (log : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  close_arrival_quiet_of_challengeCountFour now b rel selected (.inr state) quiet go
    (fun hu => by
      obtain ⟨_, _, rows, _, _⟩ := rel.witness
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := selected.target
      have hft : HasFourTuple row.state := by rw [state]; trivial
      rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h0 | h0 | h0 | h0 <;>
        rw [h0] at state <;> cases state)
    hcnt (fun _ => log)

/-- Quiet `LastAck` arrival with `challenge` discharged from `RowReadsFour`. -/
theorem lastAck_arrival_quiet_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (reads : RowReadsFour laws)
    (log : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  lastAck_arrival_quiet_of_challengeCountFour now b rel selected state quiet go
    (challengeCountFour_of_rowReads reads) log

/-- Discharge the `challenge` callback of `close_arrival_due` / `close_arrival_due_full`
from `ChallengeCountFour` using `kept : ∀ row1, TickRun ... row (arrivalClock s now) row1 → row1.state = row.state`
and `state : row.state = .Closing ∨ row.state = .LastAck`. -/
theorem close_arrival_due_challenge_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (hcnt : ChallengeCountFour laws config key) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      row1.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row1.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row1.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row1.incarnation.challenge.window_ms.val := by
  intro row1 hrun1 L nm inc hm1
  have four1 : HasFourTuple row1.state := by
    rw [kept row1 hrun1]
    exact hasFourTuple_of_closingOrLastAck state
  exact ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
    hcnt L nm row1 inc four1 hm1⟩

/-- Discharge the `challenge` callback of `close_arrival_due` / `close_arrival_due_full`
from `RowReadsFour`. -/
theorem close_arrival_due_challenge_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (reads : RowReadsFour laws) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      row1.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row1.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row1.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row1.incarnation.challenge.window_ms.val :=
  close_arrival_due_challenge_of_challengeCountFour now state kept
    (challengeCountFour_of_rowReads reads)

/-- `TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due_full` with `challenge`
discharged from `ChallengeCountFour`. -/
theorem close_arrival_due_full_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s1 L h i row
        (arrivalClock s now) closed s' ∧
      TcpLayerTopCloseArriveClosingDueSurvive.TickTimed mem laws config key L h
        (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.state = .Closing → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.send.una = row1.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row1 inc.agreed inc.proto)
    (hcnt : ChallengeCountFour laws config key)
    (log : row.state = .LastAck → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (s2 : Tcp M Bf Rn Rw Ow) (L2 : List (CallsEv Msg)) cs inc,
      TcpTopRel mem laws config key s2 L2 h →
      SelectedCloseArrival mem laws config key s2 L2 b i row1 hasFin →
      row1.state = .LastAck →
      s2.clock = arrivalClock s now →
      ActiveRowInc mem laws s2 cs L2 i row1 inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due_full now b rel selected state due
    tickOut kept go offers
    (close_arrival_due_challenge_of_challengeCountFour now state kept hcnt) log

/-- `TcpLayerTopCloseArriveClosingDueSurvive.close_arrival_due_full` with `challenge`
discharged from `RowReadsFour`. -/
theorem close_arrival_due_full_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s1 L h i row
        (arrivalClock s now) closed s' ∧
      TcpLayerTopCloseArriveClosingDueSurvive.TickTimed mem laws config key L h
        (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (go : TcpLayerTopCloseArriveClosingGo.CloseGoStep)
    (offers : row.state = .Closing → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.send.una = row1.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row1 inc.agreed inc.proto)
    (reads : RowReadsFour laws)
    (log : row.state = .LastAck → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (s2 : Tcp M Bf Rn Rw Ow) (L2 : List (CallsEv Msg)) cs inc,
      TcpTopRel mem laws config key s2 L2 h →
      SelectedCloseArrival mem laws config key s2 L2 b i row1 hasFin →
      row1.state = .LastAck →
      s2.clock = arrivalClock s now →
      ActiveRowInc mem laws s2 cs L2 i row1 inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  close_arrival_due_full_of_challengeCountFour now b rel selected state due tickOut kept go offers
    (challengeCountFour_of_rowReads reads) log

/-- Discharge `closingDueSurvive` (`TcpLayerTopCloseArriveClosingDueSurvive.closingDueSurvive_live`)
from `ChallengeCountFour` (using `(hkept row1 hrun1).trans hcl` to supply
`HasFourTuple row1.state`). -/
theorem closingDueSurvive_of_challengeCountFour
    (hcnt : ChallengeCountFour laws config key)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ TcpLayerTopCloseArriveClosingDueSurvive.ClosingTickCloses row (effNow s now) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hcl due notCloses
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
  have hkept :=
    TcpLayerTopCloseArriveClosingDueSurvive.closingDue_kept rel hslot (.inl hcl) notCloses
  refine close_arrival_due_full_of_challengeCountFour now b rel sel (.inl hcl) due
    (TcpLayerTopCloseArriveClosingDueSurvive.closingDue_tickOut
      timerTickRecordInputs timerTickDeferredReceipt due)
    hkept
    (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
    (fun _ row1 hrun1 huna1 L nm inc hm1 => ?_)
    hcnt
    (fun hla => absurd (hcl.symm.trans hla) conn.State.noConfusion)
  have hst1 : row1.state = .Closing := (hkept row1 hrun1).trans hcl
  have harr1 : arrivalClock ({ s with clock := row1.now } : Tcp M Bf Rn Rw Ow) row1.now = row1.now := by
    unfold arrivalClock
    exact ite_eq_right (Nat.lt_irrefl _)
  have hrow1_eq :
      ({ row1 with now := arrivalClock ({ s with clock := row1.now } : Tcp M Bf Rn Rw Ow) row1.now } :
        conn.Conn Bf Rn) = row1 := by
    rw [harr1]
  simpa only [hrow1_eq] using
    unaIssCrossingOffers (s := { s with clock := row1.now }) row1.now row1 L nm inc (.inl hst1) huna1
      (by simpa only [hrow1_eq] using hm1)

/-- Discharge `closingDueSurvive` directly from `RowReadsFour`. -/
theorem closingDueSurvive_of_rowReads
    (reads : RowReadsFour laws)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ TcpLayerTopCloseArriveClosingDueSurvive.ClosingTickCloses row (effNow s now) →
        ArriveObl mem laws config key s l h now b :=
  closingDueSurvive_of_challengeCountFour (challengeCountFour_of_rowReads reads)
    closeGoInputs unaIssCrossingOffers timerTickRecordInputs timerTickDeferredReceipt

/-- Discharge `lastAckDueSurvive` (`TcpLayerTopCloseArriveClosingDueSurvive.lastAckDueSurvive_live`)
from `ChallengeCountFour` (using `(hkept row1 hrun1).trans hla` to supply
`HasFourTuple row1.state`). -/
theorem lastAckDueSurvive_of_challengeCountFour
    (hcnt : ChallengeCountFour laws config key)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ TcpLayerTopCloseArriveClosingDueSurvive.ClosingTickCloses row (effNow s now) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hla due notCloses
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
  have hkept :=
    TcpLayerTopCloseArriveClosingDueSurvive.closingDue_kept rel hslot (.inr hla) notCloses
  refine close_arrival_due_full_of_challengeCountFour now b rel sel (.inr hla) due
    (TcpLayerTopCloseArriveClosingDueSurvive.closingDue_tickOut
      timerTickRecordInputs timerTickDeferredReceipt due)
    hkept
    (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
    (fun hcl => absurd (hla.symm.trans hcl) conn.State.noConfusion)
    hcnt
    (fun _ row1 _ s2 L2 cs inc rel2 sel2 hla1 hclk2 hact dg src dst net bytes decoded sg segSpec harr hrec => ?_)
  have harr2 : arrivalClock s2 (arrivalClock s now) = arrivalClock s now := by
    unfold arrivalClock
    rw [hclk2]
    exact ite_eq_right (Nat.lt_irrefl _)
  simpa only [harr2] using
    lastAckFinAckedLog (arrivalClock s now) b i row1 hasFin rel2 sel2 hla1 cs inc hact
      dg src dst net bytes decoded sg segSpec harr hrec

/-- Discharge `lastAckDueSurvive` directly from `RowReadsFour`. -/
theorem lastAckDueSurvive_of_rowReads
    (reads : RowReadsFour laws)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ TcpLayerTopCloseArriveClosingDueSurvive.ClosingTickCloses row (effNow s now) →
        ArriveObl mem laws config key s l h now b :=
  lastAckDueSurvive_of_challengeCountFour (challengeCountFour_of_rowReads reads)
    closeGoInputs timerTickRecordInputs timerTickDeferredReceipt lastAckFinAckedLog

end ClosingLastAckDischarges

/-! ## 4. Phase 3 `peerFin` (`TcpLayerTopCloseArrivePeerFin`) discharges -/

section PeerFinDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharge the `challenge` callback of `peerFin_arrival_quiet` / `peerFin_arrival`
from `ChallengeCountFour` using `openRow : IsOpenDataState row.state`. -/
theorem peerFin_challenge_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (openRow : IsOpenDataState row.state)
    (hcnt : ChallengeCountFour laws config key) :
    ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
  intro L nm inc hm
  have four : HasFourTuple ({ row with now := arrivalClock s now } : conn.Conn Bf Rn).state :=
    hasFourTuple_of_openDataState openRow
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    hcnt L nm { row with now := arrivalClock s now } inc four hm⟩

/-- Discharge the `challenge` callback of `peerFin_arrival_quiet` / `peerFin_arrival`
from `RowReadsFour`. -/
theorem peerFin_challenge_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (openRow : IsOpenDataState row.state)
    (reads : RowReadsFour laws) :
    ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  peerFin_challenge_of_challengeCountFour now openRow (challengeCountFour_of_rowReads reads)

/-- A SYN on a synchronized peer-FIN row is outside the crossing handshake. -/
theorem peerFin_crossing_of_openDataState
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (openRow : IsOpenDataState row.state) :
    ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      ∀ x : Rx, x.seg.header.flags.syn = true → crossingSynAck inc.proto x = false := by
  intro _ _ inc hm x _
  refine TcpProtoSpec.crossingSynAck_false_of_synchronized inc.agreed inc.proto x ?_
  rw [hm.phase_eq]
  cases hst : row.state <;>
    simp [IsOpenDataState, rowPhase, conn.Conn.state, hst] at openRow ⊢

/-- `TcpLayerTopCloseArrivePeerFin.peerFin_arrival_quiet` with `challenge` discharged
from `ChallengeCountFour`. -/
theorem peerFin_arrival_quiet_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArrivePeerFin.PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (hcnt : ChallengeCountFour laws config key) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArrivePeerFin.peerFin_arrival_quiet now b rel selected openRow quiet go offers
    (peerFin_challenge_of_challengeCountFour now openRow hcnt)

/-- `TcpLayerTopCloseArrivePeerFin.peerFin_arrival_quiet` with `challenge` discharged
from `RowReadsFour`. -/
theorem peerFin_arrival_quiet_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : TcpLayerTopCloseArrivePeerFin.PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (reads : RowReadsFour laws) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_quiet_of_challengeCountFour now b rel selected openRow quiet go offers
    (challengeCountFour_of_rowReads reads)

/-- `TcpLayerTopCloseArrivePeerFin.peerFin_arrival` with `challenge` discharged
from `ChallengeCountFour`. -/
theorem peerFin_arrival_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (go : TcpLayerTopCloseArrivePeerFin.PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (hcnt : ChallengeCountFour laws config key)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopCloseArrivePeerFin.peerFin_arrival now b rel selected openRow go offers
    (peerFin_challenge_of_challengeCountFour now openRow hcnt)
    onDue

/-- `TcpLayerTopCloseArrivePeerFin.peerFin_arrival` with `challenge` discharged
from `RowReadsFour`. -/
theorem peerFin_arrival_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (go : TcpLayerTopCloseArrivePeerFin.PeerFinGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (reads : RowReadsFour laws)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_of_challengeCountFour now b rel selected openRow go offers
    (challengeCountFour_of_rowReads reads) onDue

end PeerFinDischarges

/-! ## 5. Phase 1 `SynRecv` (`SynRecvDispatch`, `SynRecvConnected`, `SynRecvDue`) discharges -/

section SynRecvDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharge `synRecv_dispatch`'s `hchallenge` from `ChallengeCountFour`. -/
theorem synRecv_hchallenge_of_challengeCountFour
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hsr : row.state = .SynReceived)
    (hcnt : ChallengeCountFour laws config key) :
    ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
  intro inc hm
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    hcnt l (slotRecordId at_ row) row inc four hm⟩

/-- Discharge `synRecv_dispatch`'s `hchallenge` from `RowReadsFour`. -/
theorem synRecv_hchallenge_of_rowReads
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hsr : row.state = .SynReceived)
    (reads : RowReadsFour laws) :
    ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  synRecv_hchallenge_of_challengeCountFour hsr (challengeCountFour_of_rowReads reads)

/-- Discharge `synRecv_dispatch`'s `hchallenge` on the active incarnation in `cs`
from `RowsInvPlus`. -/
theorem synRecv_hchallenge_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_rowsInvPlus rowsPlus slot (by rw [hsr]; trivial) last

/-- Discharge `synRecv_dispatch`'s `hnc` (`(peerSyns inc.proto).any (·.isSynAck) = true`)
from `RowReadsFour`. -/
theorem synRecv_hnc_of_rowReads
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (reads : RowReadsFour laws) :
    ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true := by
  intro inc hm hpassive
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  exact (reads l (slotRecordId at_ row) row inc four hm).crossing_taken hsr hpassive inactive

/-- Discharge `synRecv_dispatch`'s `hnc` on the active incarnation in `cs` from
`RowsInvPlus`. -/
theorem synRecv_hnc_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowsInvPlus rowsPlus slot hsr inactive last hpassive

/-- **`synRecv_dispatch` over `RowsInvPlus`**, discharging BOTH `hchallenge` and `hnc`
unconditionally from `RowsInvPlus.reads` (`challenge_sync` and `crossing_taken`). -/
theorem synRecv_dispatch_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hsent : row.send.iss.val < row.send.max.val)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : SynRecvProcArm) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    have h1 := hspec.1
    revert h1
    cases net <;> exact id
  have hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ :=
    TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg srcA dstA net bytes syns ce segIn
      decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr hwake hrec_raw hseg_hdr
      hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now proto dg
      haddr hnet_of hbytes hsyns hce ?_ (hbcast_eq.symm.trans hnot_broadcast)
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have hwf := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have hmax_lt := hwf.2.2.2.2.1
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    omega
  obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := by
    obtain ⟨b, hb, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
        mem s2 at_ { row with now := eff } sg F.at2 hsr huna
    exact ⟨b, hb⟩
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel hslot hsr hprep hfull
      hwr_ok hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hslot hsr hgl hm
      hsent (hco cs inc hR hRows hgl hm) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ends ce eff hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, hce'⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ends ce eff hsr1 inactive
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, _, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
      hseq hack hflags hwin htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
<<<<<<< HEAD
    have ordinary : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
        crossingSynAck inc.proto y = false := by
=======
    have ordinary :
        ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false := by
>>>>>>> backup/claude-tcp-awaited-no-synack-pre-rebase
      intro y _
      cases passive : passiveOpen inc.proto with
      | true => exact TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen _ _ passive
      | false =>
        rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
          synRecv_hnc_of_rowsInvPlus hRowsPlus hslot hsr inactive hgl passive]
        simp
    rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
      (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent
<<<<<<< HEAD
      (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen with
=======
      (fun y hy _ _ _ hcs => absurd hcs (by rw [ordinary y hy]; decide)) hgen with
>>>>>>> backup/claude-tcp-awaited-no-synack-pre-rebase
      ⟨classified, -⟩ | crossing
    · have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
        rw [hseg_hdr]
      exact TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome F hRel hR hRows hNB hDue hslot
        hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr
        hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hU env hseg hopen hce' hgen
        classified hproc (synRecv_hchallenge_of_rowsInvPlus hRowsPlus hslot hsr hgl)
    · exact (inactive crossing.awaited).elim

/-- **`synRecv_dispatch` over `TcpTopInvPlus`**, discharging BOTH `hchallenge` and
`hnc` unconditionally. -/
theorem synRecv_dispatch_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRelPlus : TcpTopInvPlus mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hsent : row.send.iss.val < row.send.max.val)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : SynRecvProcArm) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := hRelPlus.witness
  exact synRecv_dispatch_of_rowsInvPlus now proto dg srcA dstA net bytes syns ce segIn decoded
    at_ row hRelPlus.toRel hR hRowsPlus hNB hDue hnet_of hdec hsyns hign hfind hslot hsr
    inactive hwake hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair haddr hbytes
    hce hce_eq hbelow_eq hloc_eq hret hprep hsent hco hproc

/-- **`connected_synRecv_of_routes` over `TcpTopInvPlus`**, discharging BOTH
`hchallenge` and `hnc` unconditionally from `TcpTopInvPlus`. -/
theorem connected_synRecv_of_routes_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (due : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (awaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (hco : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : SynRecvProcArm) :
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
  by_cases pending : row.incarnation.send_cold.crossing = .Awaited
  · exact awaited proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state pending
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
  have ceSpec :=
    TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by
    rw [ceInput]
    exact (TcpLayerArrive.ok_inj (ceSpec.symm.trans ceRead))
  exact synRecv_dispatch_of_tcpTopInvPlus now proto dg src dst net bytes sy ce
    input decoded slot row relPlus network decode syns ignore find selected state pending wake
    inputBytes sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses
    datagram ceRead ceEq below inputLocal returnRoute prepare sent (hco slot row selected state)
    hproc

/-- **`connected_synRecv_of_routes` with `hchallenge` and `hnc` discharged from
`RowReadsFour`.** -/
theorem connected_synRecv_of_routes_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (due : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (awaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (hco : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : SynRecvProcArm)
    (reads : RowReadsFour laws) :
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
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel prepare unsent due awaited
    hco
    (fun _ _ _ hsr hawaited => synRecv_hnc_of_rowReads hsr hawaited reads)
    hproc
    (fun _ _ _ hsr => synRecv_hchallenge_of_rowReads hsr reads)

/-- Discharge `SynRecvDueInputs.twChallenge` from `ChallengeCountFour`. -/
theorem synRecvDue_twChallenge_of_challengeCountFour
    {h : List LayerEv} (hcnt : ChallengeCountFour laws config key) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      ActiveRowInc mem laws after cs' l' slot current inc →
      current.state = .TimeWait →
      current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      current.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        current.incarnation.challenge.window_ms.val := by
  intro after l' slot current _ inc _ hact htw
  have four : HasFourTuple current.state := by rw [htw]; trivial
  exact ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
    hcnt l' (slotRecordId slot current) current inc four hact.2.2.2⟩

/-- Discharge `SynRecvDueInputs.twChallenge` from `RowReadsFour`. -/
theorem synRecvDue_twChallenge_of_rowReads
    {h : List LayerEv} (reads : RowReadsFour laws) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      ActiveRowInc mem laws after cs' l' slot current inc →
      current.state = .TimeWait →
      current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      current.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        current.incarnation.challenge.window_ms.val :=
  synRecvDue_twChallenge_of_challengeCountFour (challengeCountFour_of_rowReads reads)

/-- Discharge `SynRecvDueInputs.twChallenge` on any post-tick witness `cs'` carrying
`RecordsInv laws after cs'`. -/
theorem synRecvDue_twChallenge_of_recordsInv
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (hrec : RecordsInv laws after cs')
    (hact : ActiveRowInc mem laws after cs' l' slot current inc)
    (htw : current.state = .TimeWait) :
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val :=
  time_wait_challenge_of_recordsInv hrec htw hact

/-- Discharge `SynRecvDueInputs.twChallenge` on any post-tick witness `cs'` carrying
`RowsInvPlus mem laws config key after cs' l'`. -/
theorem synRecvDue_twChallenge_of_rowsInvPlus
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key after cs' l')
    (hact : ActiveRowInc mem laws after cs' l' slot current inc)
    (htw : current.state = .TimeWait) :
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val :=
  time_wait_challenge_of_rowsInvPlus rowsPlus htw hact

/-- Discharge `SynRecvDueInputs.hchallenge` from `ChallengeCountFour`. -/
theorem synRecvDue_hchallenge_of_challengeCountFour
    {h : List LayerEv} (hcnt : ChallengeCountFour laws config key) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      SlotSome mem after slot current → current.state = .SynReceived →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
      current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      current.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        current.incarnation.challenge.window_ms.val := by
  intro after l' slot current inc _ _ hsr hm
  have four : HasFourTuple current.state := by rw [hsr]; trivial
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
    hcnt l' (slotRecordId slot current) current inc four hm⟩

/-- Discharge `SynRecvDueInputs.hchallenge` from `RowReadsFour`. -/
theorem synRecvDue_hchallenge_of_rowReads
    {h : List LayerEv} (reads : RowReadsFour laws) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      SlotSome mem after slot current → current.state = .SynReceived →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
      current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      current.incarnation.challenge.count.val ≤ challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        current.incarnation.challenge.window_ms.val :=
  synRecvDue_hchallenge_of_challengeCountFour (challengeCountFour_of_rowReads reads)

/-- Discharge `SynRecvDueInputs.hchallenge` on the active incarnation in `cs'` from
`RecordsInv laws after cs'`. -/
theorem synRecvDue_hchallenge_of_recordsInv
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (hrec : RecordsInv laws after cs')
    (slotSome : SlotSome mem after slot current)
    (hsr : current.state = .SynReceived)
    (last : (cs' (slotRecordId slot current)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc) :
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val :=
  challengeTriple_of_recordsInv hrec slotSome (by rw [hsr]; trivial) last hm

/-- Discharge `SynRecvDueInputs.hchallenge` on the active incarnation in `cs'` from
`RowsInvPlus mem laws config key after cs' l'`. -/
theorem synRecvDue_hchallenge_of_rowsInvPlus
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key after cs' l')
    (slotSome : SlotSome mem after slot current)
    (hsr : current.state = .SynReceived)
    (last : (cs' (slotRecordId slot current)).getLast? = some inc) :
    current.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    current.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    current.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      current.incarnation.challenge.window_ms.val :=
  challengeTriple_of_rowsInvPlus rowsPlus slotSome (by rw [hsr]; trivial) last

/-- Discharge `SynRecvDueInputs.hnc` from `RowReadsFour`. -/
theorem synRecvDue_hnc_of_rowReads
    {h : List LayerEv} (reads : RowReadsFour laws) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing ≠ .Awaited →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true := by
  intro after l' slot current inc _ _ hsr hawaited hm hpassive
  have four : HasFourTuple current.state := by rw [hsr]; trivial
  exact (reads l' (slotRecordId slot current) current inc four hm).crossing_taken
    hsr hpassive hawaited

/-- Discharge `SynRecvDueInputs.hnc` on the active incarnation in `cs'` from
`RecordsInv laws after cs'`. -/
theorem synRecvDue_hnc_of_recordsInv
    {after : Tcp M Bf Rn Rw Ow} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (hrec : RecordsInv laws after cs')
    (slotSome : SlotSome mem after slot current)
    (hsr : current.state = .SynReceived)
    (hawaited : current.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs' (slotRecordId slot current)).getLast? = some inc)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_recordsInv hrec slotSome hsr hawaited last hpassive

/-- Discharge `SynRecvDueInputs.hnc` on the active incarnation in `cs'` from
`RowsInvPlus mem laws config key after cs' l'`. -/
theorem synRecvDue_hnc_of_rowsInvPlus
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {cs' : Nat → List (Inc Msg)} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key after cs' l')
    (slotSome : SlotSome mem after slot current)
    (hsr : current.state = .SynReceived)
    (hawaited : current.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs' (slotRecordId slot current)).getLast? = some inc)
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowsInvPlus rowsPlus slotSome hsr hawaited last hpassive

end SynRecvDischarges

/-! ## 6. `TcpLayerTopAssemblyDischarges` drop-in adapters -/

section AssemblyAdapters

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Drop-in adapter for `TcpLayerTopAssemblyDischarges.connected_synRecv_live`
replacing `challengeCountOk` with `ChallengeCountFour`. -/
theorem connected_synRecv_live_of_challengeCountFour
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (hcnt : ChallengeCountFour laws config key)
    (synRecvUnsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (synRecvDue : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (synRecvAwaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (synRecvCrossingOffers : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (synRecvNoCrossSynAck : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      row.incarnation.send_cold.crossing ≠ .Awaited → ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    (synRecvGoStepSyn : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn) :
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
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  refine TcpLayerTopHandshakeSynRecvConnected.connected_synRecv_of_routes rel
    (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel))
    synRecvUnsent synRecvDue synRecvAwaited synRecvCrossingOffers synRecvNoCrossSynAck
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go
      (TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn))
    (fun _ _ _ hsr => synRecv_hchallenge_of_challengeCountFour hsr hcnt)

/-- Drop-in adapter for `TcpLayerTopAssemblyDischarges.connected_synRecv_live`
discharging BOTH `challengeCountOk` and `synRecvNoCrossSynAck` from `RowReadsFour`. -/
theorem connected_synRecv_live_of_rowReads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (reads : RowReadsFour laws)
    (synRecvUnsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (synRecvDue : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (synRecvAwaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (synRecvCrossingOffers : ∀ (at_ : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    (synRecvGoStepSyn : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn) :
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
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  connected_synRecv_of_routes_of_rowReads rel
    (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now rel))
    synRecvUnsent synRecvDue synRecvAwaited synRecvCrossingOffers
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go
      (TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs synRecvGoStepSyn))
    reads

/-- Drop-in adapter for `TcpLayerTopAssemblyDischarges.closeInputs_live`
replacing `challengeCountOk` with `ChallengeCountFour` and discharging
`closeCrossingSynAck` unconditionally via `peerFin_crossing_of_openDataState`. -/
theorem closeInputs_live_of_challengeCountFour
    (total : PrepareTotal mem laws config key)
    (hcnt : ChallengeCountFour laws config key)
    (twRowFacts : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (b : Bl),
      TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b)
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem laws config key s l h now b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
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
      time_wait_challenge := time_wait_challenge_of_challengeCountFour hcnt
      time_wait_no_room := twNoRoom now b rel phase
      closing := fun i row hasFin sel hcl => by
        by_cases hquiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
        · exact closing_arrival_quiet_of_challengeCountFour now b rel sel hcl hquiet
            (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
            (fun hu L nm inc hm => unaIssCrossingOffers now row L nm inc (.inl hcl) hu hm)
            hcnt
        · exact closingDue now b rel phase i row hasFin sel hcl (Classical.not_not.mp hquiet)
      last_ack := fun i row hasFin sel hla => by
        by_cases hquiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
        · exact lastAck_arrival_quiet_of_challengeCountFour now b rel sel hla hquiet
            (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
            hcnt
            (lastAckFinAckedLog now b i row hasFin rel sel hla hquiet)
        · exact lastAckDue now b rel phase i row hasFin sel hla (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        peerFin_arrival_of_challengeCountFour now b rel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun hu L nm inc hm => by
            obtain ⟨_, _, rows, _, _⟩ := rel.witness
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
            have hft : HasFourTuple row.state := hasFourTuple_of_openDataState hopen
            have hfw1 : row.state = .FinWait1 := by
              rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h0 | h0 | h0 | h0
              · rw [h0] at hopen; cases hopen
              · rw [h0] at hopen; cases hopen
              · exact h0
              · rw [h0] at hopen; cases hopen
            exact unaIssCrossingOffers now row L nm inc (.inr hfw1) hu hm)
          hcnt
          (fun hdue => peerFinDue now b rel phase i row sel hopen hdue) }

/-- Drop-in adapter for `TcpLayerTopAssemblyDischarges.closeInputs_live`
discharging BOTH `challengeCountOk` and `twRowFacts` (plus `closeCrossingSynAck`)
directly from `RowReadsFour`. -/
theorem closeInputs_live_of_rowReads
    (total : PrepareTotal mem laws config key)
    (reads : RowReadsFour laws)
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem laws config key s l h now b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b) :
    CloseInputs mem laws config key :=
  closeInputs_live_of_challengeCountFour total
    (challengeCountFour_of_rowReads reads)
    (fun b _ _ => twRowFacts_of_rowReadsFour reads b)
    twNoRoom closeGoInputs peerFinGoInputs unaIssCrossingOffers
    closingDue lastAckDue lastAckFinAckedLog peerFinDue

/-- `CloseArrivalInputs` on `TcpTopInvPlus` (`RowsInvPlus`), discharging
`twRowFacts` from `TcpTopInvPlus` (`twRowFacts_of_tcpTopInvPlus`),
`closeCrossingSynAck` via `peerFin_crossing_of_openDataState`, and all
challenge-ACK obligations from `ChallengeCountFour`. -/
theorem closeInputs_plus_of_challengeCountFour
    (total : PrepareTotal mem laws config key)
    (hcnt : ChallengeCountFour laws config key)
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem laws config key s l h now b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      CloseArrivalInputs mem laws config key s l h now b := by
  intro s l h now b hRelPlus phase
  have rel := hRelPlus.toRel
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  exact TcpLayerTopCloseArrivalInputs.close_arrival_inputs now b rel total
    { time_wait_due_listener :=
        TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener rel total hoffer
      time_wait_stay := TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_tcpTopInvPlus hRelPlus b)
      time_wait_retransmit := fun _ _ _ sel htw => by
        obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
        exact hact.2.2.2.tw_retransmit_clear htw
      time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
      time_wait_challenge := time_wait_challenge_of_challengeCountFour hcnt
      time_wait_no_room := twNoRoom now b rel phase
      closing := fun i row hasFin sel hcl => by
        by_cases hquiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
        · exact closing_arrival_quiet_of_challengeCountFour now b rel sel hcl hquiet
            (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
            (fun hu L nm inc hm => unaIssCrossingOffers now row L nm inc (.inl hcl) hu hm)
            hcnt
        · exact closingDue now b rel phase i row hasFin sel hcl (Classical.not_not.mp hquiet)
      last_ack := fun i row hasFin sel hla => by
        by_cases hquiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
        · exact lastAck_arrival_quiet_of_challengeCountFour now b rel sel hla hquiet
            (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
            hcnt
            (lastAckFinAckedLog now b i row hasFin rel sel hla hquiet)
        · exact lastAckDue now b rel phase i row hasFin sel hla (Classical.not_not.mp hquiet)
      peer_fin := fun i row sel hopen =>
        peerFin_arrival_of_challengeCountFour now b rel sel hopen
          (TcpLayerTopCloseArrivePeerFin.peerFinGoStep_of_inputs peerFinGoInputs)
          (fun hu L nm inc hm => by
            obtain ⟨_, _, rows, _, _⟩ := rel.witness
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
            have hft : HasFourTuple row.state := hasFourTuple_of_openDataState hopen
            have hfw1 : row.state = .FinWait1 := by
              rcases (rows.syn_una_iss_sync i row hslot hft).2 hu with h0 | h0 | h0 | h0
              · rw [h0] at hopen; cases hopen
              · rw [h0] at hopen; cases hopen
              · exact h0
              · rw [h0] at hopen; cases hopen
            exact unaIssCrossingOffers now row L nm inc (.inr hfw1) hu hm)
          hcnt
          (fun hdue => peerFinDue now b rel phase i row sel hopen hdue) }

/-- `CloseArrivalInputs` on `TcpTopInvPlus` (`RowsInvPlus`) from `RowReadsFour`. -/
theorem closeInputs_plus_of_rowReads
    (total : PrepareTotal mem laws config key)
    (reads : RowReadsFour laws)
    (twNoRoom : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
        s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
        (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
          TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
          TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
        ArriveObl mem laws config key s l h now b)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (closingDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE)
    (peerFinDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row,
        SelectedCloseArrival mem laws config key s l b i row true →
        IsOpenDataState row.state →
        (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      CloseArrivalInputs mem laws config key s l h now b :=
  closeInputs_plus_of_challengeCountFour total (challengeCountFour_of_rowReads reads)
    twNoRoom closeGoInputs peerFinGoInputs unaIssCrossingOffers
    closingDue lastAckDue lastAckFinAckedLog peerFinDue

end AssemblyAdapters

#print axioms challengeCount_of_rowReads
#print axioms challengeWindow_le_now_of_rowReads
#print axioms challengeTriple_of_rowReads
#print axioms challengeTriple_bumped_of_rowReads
#print axioms rowReads_of_now_bump
#print axioms rowReads_of_recordsInv
#print axioms rowReads_of_rowsInvPlus
#print axioms rowReads_of_activeRowInc
#print axioms rowReads_of_rowsInvPlus_active
#print axioms challengeCount_of_recordsInv
#print axioms challengeCount_of_rowsInvPlus
#print axioms challengeTriple_of_recordsInv
#print axioms challengeTriple_of_rowsInvPlus
#print axioms challengeTriple_of_activeRowInc
#print axioms challengeTriple_of_rowsInvPlus_active
#print axioms challengeTriple_bumped_of_recordsInv
#print axioms challengeTriple_bumped_of_rowsInvPlus
#print axioms crossingTaken_of_rowReads
#print axioms crossingTaken_of_recordsInv
#print axioms crossingTaken_of_rowsInvPlus
#print axioms rowReadsAll_iff_rowReadsFour
#print axioms challengeCountFour_of_rowReads
#print axioms challengeCountFour_of_rowReadsAll
#print axioms challengeCountFour_of_challengeCountOk
#print axioms twRowFacts_of_recordsInv
#print axioms twRowFacts_of_rowsInvPlus
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms twRowFacts_of_rowReadsFour
#print axioms time_wait_challenge_of_rowReads
#print axioms time_wait_challenge_of_challengeCountFour
#print axioms time_wait_challenge_of_rowReadsFour
#print axioms time_wait_challenge_of_recordsInv
#print axioms time_wait_challenge_of_rowsInvPlus
#print axioms close_quiet_challenge_of_challengeCountFour
#print axioms close_quiet_challenge_of_rowReads
#print axioms close_quiet_of_rowReads
#print axioms close_arrival_quiet_of_challengeCountFour
#print axioms close_arrival_quiet_of_rowReads
#print axioms closing_arrival_quiet_of_challengeCountFour
#print axioms closing_arrival_quiet_of_rowReads
#print axioms lastAck_arrival_quiet_of_challengeCountFour
#print axioms lastAck_arrival_quiet_of_rowReads
#print axioms close_arrival_due_challenge_of_challengeCountFour
#print axioms close_arrival_due_challenge_of_rowReads
#print axioms close_arrival_due_full_of_challengeCountFour
#print axioms close_arrival_due_full_of_rowReads
#print axioms closingDueSurvive_of_challengeCountFour
#print axioms closingDueSurvive_of_rowReads
#print axioms lastAckDueSurvive_of_challengeCountFour
#print axioms lastAckDueSurvive_of_rowReads
#print axioms peerFin_challenge_of_challengeCountFour
#print axioms peerFin_challenge_of_rowReads
#print axioms peerFin_crossing_of_openDataState
#print axioms peerFin_arrival_quiet_of_challengeCountFour
#print axioms peerFin_arrival_quiet_of_rowReads
#print axioms peerFin_arrival_of_challengeCountFour
#print axioms peerFin_arrival_of_rowReads
#print axioms synRecv_hchallenge_of_challengeCountFour
#print axioms synRecv_hchallenge_of_rowReads
#print axioms synRecv_hchallenge_of_rowsInvPlus
#print axioms synRecv_hnc_of_rowReads
#print axioms synRecv_hnc_of_rowsInvPlus
#print axioms synRecv_dispatch_of_rowsInvPlus
#print axioms synRecv_dispatch_of_tcpTopInvPlus
#print axioms connected_synRecv_of_routes_of_tcpTopInvPlus
#print axioms connected_synRecv_of_routes_of_rowReads
#print axioms synRecvDue_twChallenge_of_challengeCountFour
#print axioms synRecvDue_twChallenge_of_rowReads
#print axioms synRecvDue_twChallenge_of_recordsInv
#print axioms synRecvDue_twChallenge_of_rowsInvPlus
#print axioms synRecvDue_hchallenge_of_challengeCountFour
#print axioms synRecvDue_hchallenge_of_rowReads
#print axioms synRecvDue_hchallenge_of_recordsInv
#print axioms synRecvDue_hchallenge_of_rowsInvPlus
#print axioms synRecvDue_hnc_of_rowReads
#print axioms synRecvDue_hnc_of_recordsInv
#print axioms synRecvDue_hnc_of_rowsInvPlus
#print axioms connected_synRecv_live_of_challengeCountFour
#print axioms connected_synRecv_live_of_rowReads
#print axioms closeInputs_live_of_challengeCountFour
#print axioms closeInputs_live_of_rowReads
#print axioms closeInputs_plus_of_challengeCountFour
#print axioms closeInputs_plus_of_rowReads

end TcpLayerTopChallengeWire
