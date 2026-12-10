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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.DataQuietEstLive
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuiet

variable {cookieKey : Option TcpCookieKey}

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

section Producers

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Direct discharge of `dataQuietOther`** (`row.state ∈ {.FinWait1, .FinWait2, .CloseWait}`,
`FIN = false`, not due at `effNow base effective`, unicast destination):
`FinWait2` and `CloseWait` discharge `CrossingOffers` unconditionally; only
`FinWait1` with `SND.UNA = ISS` invokes `unaIssCrossingOffers` (rewritten along
`effNow base effective = effNow s now`). -/
theorem dataQuietOther_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : (DataQuietGoInputs cookieKey))
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    [noCookie : NoCookieKey cookieKey] :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b rel0 proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce hroute rel hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hclk_eq : arrivalClock base effective = arrivalClock s now := by
    rw [arrivalClock_eq_effNow, arrivalClock_eq_effNow]
    exact effNow_route_eq mem s base now effective ce hroute
  obtain ⟨_, -, hRowsB, -, -⟩ := rel.witness
  have htarg0 := htarg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := htarg0
  refine dataQuiet_open_step now effective b proto dg src dst net bytes sy ce at_ row
    rel0 hb ha hn hd huni hsy hce rel hclk htarg hopen hnotDue
    (dataQuietGoStep_of_inputs dataQuietGoInputs) ?_ challengeCountOk
  intro hu L nm inc hm
  rcases hst with hfw1 | hfw2 | hcw
  · rw [hclk_eq] at hm ⊢
    exact unaIssCrossingOffers (s := s) now row L nm inc (.inr hfw1) hu hm
  · exact absurd hu (una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hfw2]; decide))
  · exact absurd hu (una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hcw]; decide))

/-- **End-to-end `TcpLayerTopPhases.DataArrive` producer**: combines `dataDue`
(at `effNow s now`) with `arrive_selected_of_general_step_unicast`,
`dataQuietEst_live`, and `dataQuietOther_live` (threading `DestinationUnicast b`
and `effNow base effective = effNow s now` internally). -/
theorem dataArrive_of_due_and_go
    (dataDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key cookieKey s l h now b)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : (DataQuietGoInputs cookieKey))
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    [noCookie : NoCookieKey cookieKey] :
    DataArrive mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b rel phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  by_cases hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDue now b rel at_ row htarg hopen hdue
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
    cases hst : row.state with
    | Established =>
      exact dataQuietEst_live challengeCountOk dataQuietGoInputs now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' hst hnotDueB
    | FinWait1 =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inl hst) hnotDueB
    | FinWait2 =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inr (.inl hst)) hnotDueB
    | CloseWait =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inr (.inr hst)) hnotDueB
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hst] at hopen

end Producers

#print axioms dataQuietOther_live
#print axioms dataArrive_of_due_and_go

end TcpLayerTopDataArriveQuiet
