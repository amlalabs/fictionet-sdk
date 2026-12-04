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
import TcpLayer.Lemmas.Challenge.Wire.SynRecvDueHchallengeOfChallengeCountFour
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinArrival
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Tw.Facts.OfReopenFromTimeWait
import TcpLayer.Lemmas.Close.Tw.Facts.TimeWaitChallengeOfRowReads
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard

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
open TcpLayerTopTimersTickTake (TickRun)

set_option autoImplicit false

namespace TcpLayerTopChallengeWire

section TimeWaitDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 2. Phase 3 TIME-WAIT (`TwRowFacts` and `time_wait_challenge`) discharges -/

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

end TimeWaitDischarges

section PeerFinDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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

section SynRecvDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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

end SynRecvDischarges

#print axioms twRowFacts_of_recordsInv
#print axioms twRowFacts_of_rowsInvPlus
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms twRowFacts_of_rowReadsFour
#print axioms time_wait_challenge_of_rowReads
#print axioms time_wait_challenge_of_rowReadsFour
#print axioms peerFin_arrival_quiet_of_challengeCountFour
#print axioms peerFin_arrival_quiet_of_rowReads
#print axioms peerFin_arrival_of_challengeCountFour
#print axioms peerFin_arrival_of_rowReads
#print axioms synRecvDue_twChallenge_of_rowReads
#print axioms synRecvDue_hchallenge_of_rowReads
#print axioms synRecvDue_hchallenge_of_rowsInvPlus
end TcpLayerTopChallengeWire
