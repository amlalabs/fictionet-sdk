import FictionetLayerTcp
import TcpLayer.Lemmas.Timers.ProbeOwedLate
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveFreeOfRowTick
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PeerFinDueArrivePlus
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinArrivalPlus
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinGoPlusStepOfInputsResidual
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.CloseDueCompose.ArriveOpenSyncTotalEstData
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (PeerFinDeferredControl take_general_open_after_kept_tick_row
  take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoInputsResidual PeerFinGoPlusStep
  peerFinGoPlusStep_of_inputsResidual peerFin_arrival_plus)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PeerFinDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Discharge `PeerFinKeptPlusArm` directly from `PeerFinGoPlusStep`:**
uses `rowsPlus1 : RowsInvPlus` on the post-tick host to discharge `challengeCountOk`,
`unaIssCrossingOffers`, and the `RowRecords` premise of `PeerFinGoPlusStep` directly. -/
theorem peerFinKeptPlus_of_goPlus
    (goPlus : (PeerFinGoPlusStep cookieKey deviceMtu)) :
    PeerFinKeptPlusArm mem laws config key cookieKey deviceMtu := by
  intro s l h now b i row net bytes sy ce rows after1 cT0 events cs1 mtu
    _ selected openRow unicast relS observed targetS publicRun
    hstep htick frame curSlot curState relPlus1 reads1 rowsPlus1 nb1 due1 at1 on1
  have rel1 := relPlus1.toRel
  have rows1 := rowsPlus1.1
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
    TcpLayerFindFor.find_for_same hfind rfl
  have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
  have hnow1_t : now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    show (effNow start now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    rw [effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have hce_eq : ce = dgCeBit dg :=
    hce.symm.trans (ce_of_eq_dgCeBit haddr hnet)
  subst hce_eq
  -- Read `TickRun` + `tick_settles_open` + `tick_fixed_open` on the kept ticked row `cT0`
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have a17 := (hwfA.connected h4tA).config_valid
  have a18 := (hwfA.connected h4tA).estimate_bounded
  have a26 := (hwfA.connected h4tA).congestion_wf
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max (callTime now) start.clock.val := effNow_val start now
    omega
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact openRow
  have h4t1 : HasFourTuple cT0.state := open_data_has_four_tuple hopen1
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
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA openRow hstepA hwakeA hdue htc curState
      have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed
        _ _ _ _ cT now1 hnow1' hfixed⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨far, _⟩)
          · exact hdue h0
          · have bound : now1.val < seq.FAR.val := by
              change (effNow start now).val < seq.FAR.val
              rw [effNow_val]
              exact relS.clock_inv.call_max_lt_far now
            exact Nat.lt_irrefl _ (far ▸ bound)
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some rowNow)) i = ok (some rowNow)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (ok_inj hcur)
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
  -- Extract segment, record, and `RowRecords` facts on `(after1, cs1, L1, cT0)`
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L1 now1 = now1.val := by
    have hclock : after1.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest L1 :=
      rel1.clock_inv.clock_eq
    unfold Machines.Rfc.clock
    rw [← hclock, hclk1]
    exact TcpLayerStepClock.max_callTime_self _
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨inc, hlast, hmatch, _⟩ := ((rows1.slot_wf i cT0 curSlot).connected h4t1).matched
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec1 : LiveRecords deviceMtu (runsLaw laws) cT0 inc := (rowsPlus1.2.records i cT0 curSlot).live hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    (config.receive_bytes (slotRecordId i cT0)) key hrec1.records.2.1 h4t1
  have hst6 := open_data_state6 (st := cT0.state) hopen1
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t1
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot rows1 curSlot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers rows1 reads1 curSlot hst6
      hlast hmatch hco)
    (Nat.lt_of_le_of_lt (rel1.clock_inv.row_now_le i cT0 curSlot) rel1.clock_inv.clock_lt_far)
    (TcpLayerTopTimersWaits.probe_owed_late_of_slot rel1.clock_inv reads1 rows1 due1 curSlot hst6 hlast hmatch
      (by rw [hclk1, hnow1]))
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
    injection (Result.ok_injective hdec') with hdd; subst hdd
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
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key (micros := after1.micros) decoded sg bytes net decoded.fields.source_port
        decoded.fields.destination_port
    (dgCeBit dg) (TcpEffect.rowSynOffer cT0 sg) now1 hrowTick1 (open_data_open_with_state hopen1)
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes (dgCeBit dg) (TcpEffect.rowSynOffer cT0 sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer cT0 sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (open_data_state_ne hopen1).2.1))
    (Or.inr hfin_u8)
    (open_data_state_ne hopen1).2.2.2.1
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key after1.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg)
      (TcpEffect.rowSynOffer cT0 sg) now1 =
        ok (arrive.Reply.None, TcpEffect.waitedRow final) := by
    rw [hrow_arr, hroute.trans hrun, TcpEffect.thenWaits_ok]
  have hcT0_far : cT0.now.val < seq.FAR.val :=
    Nat.lt_of_le_of_lt (rel1.clock_inv.row_now_le i cT0 curSlot) rel1.clock_inv.clock_lt_far
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with (config.receive_bytes (slotRecordId i cT0)) key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hce' hrun hcT0_far
  -- The tick keeps the row open in an open data state and the row arrival ticks it no
  -- further (`rowTick cT0 now1 = ok cT0`), so the general path reads no MTU.
  have keptRow : ∀ eff s1 decoded' sg', Tcp.step_clock mem start now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' →
      TcpLayerArriveSynMtu.RowKept mem s1 net decoded' eff := by
    intro eff s1 decoded' sg' c decode' _
    obtain rfl : decoded' = decoded := by
      cases Result.ok_injective (decode'.symm.trans hdec); rfl
    rw [hclk0] at c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
    refine ⟨i, hfind0, fun b s2 tick => ?_⟩
    rw [htick0] at tick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj tick)
    have nl : cT0.incarnation.state ≠ .Listen := (open_data_state_ne hopen1).2.2.1
    obtain ⟨-, -, -, readCur⟩ := curSlot
    exact ⟨rfl, cT0, readCur, nl, (open_data_state_ne hopen1).2.1,
      TcpLayerArriveSynMtu.arriveFree_of_rowTick mem hrowTick1 nl⟩
  have finish : ∀ (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      TcpTopRel mem laws config key cookieKey deviceMtu afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L1 es' now1.val now1.val →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
    intro afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ (TcpLayerTakeGeneral.of_run_with_mtu mem
        (TcpLayerArriveSynMtu.run_row_kept laws keptRow (TcpLayerTakeGeneral.to_run mem htake))),
      trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        TcpTopRel mem laws config key cookieKey deviceMtu afterF (l ++ (events ++ es')) (h ++ [.below b]))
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
      cT0 sg.seq hns (TcpLayerReset.closeReport_aborted hns (open_data_state_ne hopen1).2.1) env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = cT0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt cT0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = cT0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec cT0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    have idle : TcpEffect.waitedRow final = final := TcpEffect.waitedRow_idle (by subst hc'; rfl)
      (TcpEffect.finUnsent_none final (by subst hc'; rfl))
    rw [idle] at harr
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
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId i cT0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true) (fun ht => absurd ht Bool.false_ne_true)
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
      (by rw [hclk1]; exact (TcpLayerStepClock.max_callTime_self _).symm)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes cT0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1.host_queue.advice_owed_sound hadv i cT0 curSlot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (Or.inl ⟨rfl, rfl⟩)
      (by rw [env.phase]; rfl) rfl rfl rfl
      hwf.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    exact finish afterR _ htake hR1 hAt hOT
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle hinv_at =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt :=
      ⟨_, _, _, _, _, _, hrowN.eq⟩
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
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId i cT0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced _ _ inc.proto _ = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t1 hcT0_far
          (config.receive_bytes (slotRecordId i cT0)) key rfl]
        exact hp)
      (fun ht => (hthrottle ht).2.2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (open_data_state_ne hopen1).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).now.val -
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : cT0.agreed.ecn = .On ∨ cT0.state = .SynSent →
        (eceOn (inc.proto ++ [.received xN]) = true ↔
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).ecn.ece_owed = true) := by
      intro on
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
        exact (hmatch.ecn_sync h4t1).2.2.2.1 on
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm invAt).reports.pending ||
        after1.reports_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl)
      (hdrop_ack := fun _ received => absurd received (open_data_state_ne hopen1).2.2.2.1)
      (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm
      (fun _ => TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.phase) (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (TcpLayerStepClock.max_callTime_self _).symm)
      rfl rfl rfl rfl rfl hrep_after rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
      hrowN.challenge_le (by change cT0.now.val = after1.clock.val; rw [hnow1, hclk1])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t1 hcT0_far
        (congrArg UScalar.val hnow1).symm hinv_at)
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
    have hcurSlot2 := curSlot
    obtain ⟨-, -, -, hr1⟩ := hcurSlot2
    rw [hr1] at erow'; obtain rfl := ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' (TcpEffect.waitedRow final)
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := back' (some (TcpEffect.waitedRow final))
      reports_owed := final.reports.pending || after1.reports_owed }
    have hrep' : s'.reports_owed = (after1.reports_owed || cT0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || after1.reports_owed) =
        (after1.reports_owed || cT0.reports.pending || final.reports.pending)
      cases hp : cT0.reports.pending with
      | false => cases final.reports.pending <;> cases after1.reports_owed <;> rfl
      | true =>
        cases hro : after1.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := rel1.host_queue.reports_owed_sound hro i cT0 curSlot
          rw [hp] at this; cases this
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L1 now1 := by
      rw [hL1]; exact congrArg UScalar.val hclk1
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows j := by
      intro j hj
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some (TcpEffect.waitedRow final)) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) i = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      goPlus (m := m) rel1 reads1 rows1 nb1 due1 curSlot
        hopen1 hcs_eq hmatch hrec1 env hco hnow0 hrecv hdec hseg rfl rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (by simp [arv, dgArrival])
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd (by rw [hnow1]; exact hact)
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (hss := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen1).2.2.2.2) (handoffIssued := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen1).2.2.2.1) rel1 reads1
      rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
      (by rw [hclk1]; exact (TcpLayerStepClock.max_callTime_self _).symm) rfl rfl rfl rfl rfl hrep'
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
    have relA : TcpTopRel mem laws config key cookieKey deviceMtu afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [hL1] at atS' onS'
    exact finish afterP esP htake relA atS' onS'

/-- **Discharge `PeerFinKeptPlusArm` directly from `PeerFinGoInputsResidual`:**
zero `challengeCountOk`, zero `unaIssCrossingOffers`, zero full `PeerFinGoInputs`. -/
theorem peerFinKeptPlus_of_inputsResidual
    (res : PeerFinGoInputsResidual cookieKey deviceMtu)
    (untaken : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep cookieKey deviceMtu))
    (keptJoin : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep cookieKey deviceMtu)) :
    PeerFinKeptPlusArm mem laws config key cookieKey deviceMtu :=
  (peerFinKeptPlus_of_goPlus (peerFinGoPlusStep_of_inputsResidual res untaken keptJoin))

/-- **Drop-in full (quiet + due) peer-`<FIN>` arrival over `TcpTopInvPlus`:**
composes `TcpLayerTopCloseArrivePeerFinInputs.peerFin_arrival_plus` with
`peerFin_due_arrive_plus` and `peerFinKeptPlus_of_inputsResidual`, **eliminating `peerFinDue`**,
`PrepareTotal`, `challengeCountOk`, `unaIssCrossingOffers`, `timerTickRecordInputs`, and
`timerTickDeferredReceipt` completely. -/
theorem peerFin_arrival_plus_of_residuals
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (finRes : PeerFinGoInputsResidual cookieKey deviceMtu)
    (untaken : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep cookieKey deviceMtu))
    (keptJoin : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep cookieKey deviceMtu))
    (deferredControl : PeerFinDeferredControl mem laws config key cookieKey deviceMtu)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true)
    (openRow : IsOpenDataState row.state)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
    (peerFin_arrival_plus now b relPlus selected openRow
    (peerFinGoPlusStep_of_inputsResidual finRes untaken keptJoin)
    (fun hdue =>
      peerFin_due_arrive_plus (v6ev := v6ev) prepare deferredControl (peerFinKeptPlus_of_inputsResidual finRes untaken keptJoin)
        b relPlus selected openRow ⟨hdue.1, hdue.2⟩ deferred))

end PeerFinDuePlus

#print axioms peerFinKeptPlus_of_goPlus
#print axioms peerFinKeptPlus_of_inputsResidual
#print axioms peerFin_arrival_plus_of_residuals

end TcpLayerTopCloseArriveDuePlus

