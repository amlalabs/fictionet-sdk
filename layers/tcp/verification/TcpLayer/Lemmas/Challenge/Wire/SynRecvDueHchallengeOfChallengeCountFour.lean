import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TickRowForTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopCloseArrivalRoute (SelectedCloseArrival TimeWaitArrivalDue CloseArrivalInputs)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival)
open TcpLayerTopCloseArriveCommon (dgCeBit dgArrival)
open TcpLayerTopHandshakeArriveBase (netOf netSwap received_swap)
open TcpLayerTopHandshakeSynRecvFront (arrOf)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopHandshakeSynRecvDispatchProc (SynRecvProcArm)
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerStepClock (effNow)
open TcpLayerTickRowForTake (TickRun)

set_option autoImplicit false

namespace TcpLayerTopChallengeWire

section CoreReadback

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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
   - `synRecv_dispatch_of_rowsInvPlus`,
     `synRecv_dispatch_of_tcpTopInvPlus` (unconditionally discharging both
     `hchallenge` and `hnc` from `TcpTopInvPlus`).
   - `connected_synRecv_of_routes_of_tcpTopInvPlus` (unconditionally discharging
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

/-! ## 1. Core `RowReads`, `RecordsInv`, and `RowsInvPlus` challenge-ACK readback -/

/-- Every `IsOpenDataState` row has a four-tuple. -/
theorem hasFourTuple_of_openDataState {st : conn.State} (h : IsOpenDataState st) :
    HasFourTuple st :=
  TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple h

/-- Every `.Closing` or `.LastAck` row has a four-tuple. -/
theorem hasFourTuple_of_closingOrLastAck {st : conn.State}
    (h : st = .Closing ∨ st = .LastAck) : HasFourTuple st := by
  rcases h with h0 | h0 <;> rw [h0] <;> trivial

/-- Extract the RFC 5961 challenge window timestamp bound `window_ms ≤ now` from
`RowReads` on any four-tuple row. -/
theorem challengeWindow_le_now_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads row inc) (four : HasFourTuple row.state) :
    row.incarnation.challenge.window_ms.val ≤ row.now.val :=
  (reads.challenge_sync four).1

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
  ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
    challengeCount_of_rowReads rb key reads four⟩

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

section TimeWaitDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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
  exact ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2.1,
    hcnt l (slotRecordId i row) row inc four act.2.2.2⟩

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

section ClosingLastAckDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 3. Phase 3 `Closing` & `LastAck` quiet and due-survival discharges -/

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
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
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
  exact ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2.1,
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

end ClosingLastAckDischarges

section PeerFinDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 4. Phase 3 `peerFin` (`TcpLayerTopCloseArrivePeerFin`) discharges -/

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
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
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

end PeerFinDischarges

section SynRecvDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 5. Phase 1 `SynRecv` (`SynRecvDispatch`, `SynRecvConnected`, `SynRecvDue`) discharges -/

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
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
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

/-- Discharge `synRecv_dispatch`'s `hnc` (`(peerSyns inc.proto).any (·.isSynAck) = true`)
from `RowReadsFour`. -/
theorem synRecv_hnc_of_rowReads
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (reads : RowReadsFour laws) :
    ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true := by
  intro inc hm initial
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  exact (reads l (slotRecordId at_ row) row inc four hm).crossing_taken hsr initial inactive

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
  exact ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2.1,
    hcnt l' (slotRecordId slot current) current inc four hact.2.2.2⟩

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
  exact ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
    hcnt l' (slotRecordId slot current) current inc four hm⟩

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

/-- Discharge `SynRecvDueInputs.hnc` from `RowReadsFour`. -/
theorem synRecvDue_hnc_of_rowReads
    {h : List LayerEv} (reads : RowReadsFour laws) :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      {slot : Usize} {current : conn.Conn Bf Rn} {inc : Inc Msg},
      TcpTopRel mem laws config key after l' h →
      SlotSome mem after slot current → current.state = .SynReceived →
      current.incarnation.send_cold.crossing ≠ .Awaited →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot current) current inc →
      (ourSyns inc.proto).any (·.isInitialSyn) = true → (peerSyns inc.proto).any (·.isSynAck) = true := by
  intro after l' slot current inc _ _ hsr hawaited hm initial
  have four : HasFourTuple current.state := by rw [hsr]; trivial
  exact (reads l' (slotRecordId slot current) current inc four hm).crossing_taken
    hsr initial hawaited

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
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_recordsInv hrec slotSome hsr hawaited last initial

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
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowsInvPlus rowsPlus slotSome hsr hawaited last initial

end SynRecvDischarges

#print axioms challengeWindow_le_now_of_rowReads
#print axioms challengeTriple_bumped_of_rowReads
#print axioms rowReads_of_rowsInvPlus
#print axioms rowReads_of_activeRowInc
#print axioms rowReads_of_rowsInvPlus_active
#print axioms challengeCount_of_recordsInv
#print axioms challengeCount_of_rowsInvPlus
#print axioms challengeTriple_of_recordsInv
#print axioms challengeTriple_of_activeRowInc
#print axioms challengeTriple_of_rowsInvPlus_active
#print axioms challengeTriple_bumped_of_recordsInv
#print axioms challengeTriple_bumped_of_rowsInvPlus
#print axioms rowReadsAll_iff_rowReadsFour
#print axioms challengeCountFour_of_rowReads
#print axioms challengeCountFour_of_rowReadsAll
#print axioms challengeCountFour_of_challengeCountOk
#print axioms time_wait_challenge_of_challengeCountFour
#print axioms time_wait_challenge_of_recordsInv
#print axioms time_wait_challenge_of_rowsInvPlus
#print axioms close_quiet_challenge_of_challengeCountFour
#print axioms close_quiet_challenge_of_rowReads
#print axioms close_arrival_due_challenge_of_challengeCountFour
#print axioms close_arrival_due_challenge_of_rowReads
#print axioms peerFin_challenge_of_challengeCountFour
#print axioms peerFin_challenge_of_rowReads
#print axioms peerFin_crossing_of_openDataState
#print axioms synRecv_hchallenge_of_challengeCountFour
#print axioms synRecv_hchallenge_of_rowReads
#print axioms synRecv_hnc_of_rowReads
#print axioms synRecvDue_twChallenge_of_challengeCountFour
#print axioms synRecvDue_twChallenge_of_recordsInv
#print axioms synRecvDue_twChallenge_of_rowsInvPlus
#print axioms synRecvDue_hchallenge_of_challengeCountFour
#print axioms synRecvDue_hchallenge_of_recordsInv
#print axioms synRecvDue_hnc_of_rowReads
#print axioms synRecvDue_hnc_of_recordsInv
#print axioms synRecvDue_hnc_of_rowsInvPlus

end TcpLayerTopChallengeWire
