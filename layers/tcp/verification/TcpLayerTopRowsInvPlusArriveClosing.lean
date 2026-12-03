import TcpLayerTopRowsInvPlusArriveOpenData
import TcpLayerStepClock

/-! # `CLOSING` / `LAST-ACK` arrival producers over `TcpTopInvPlus` (`TcpLayerTopRowsInvPlusArriveClosing`)

The post-kept-tick `CLOSING` / `LAST-ACK` arrival (`closing_due_kept_plus`) and the full quiet and
due arrivals built on it (`closing_due_arrive_plus`, `lastAck_due_arrive_plus`). They sit after
`TcpLayerTopRowsInvPlusArriveOpenData` so the kept arrival takes the state-generic records steps
of every arm (`arrive_reset_step_with` with `arrive_reset_recordsStep`,
`arrive_nonProcess_step_records`, `lastAck_close_step` with `lastAck_close_recordsStep`, and
`arrive_process_step_records_of_out` with `OpenGoRowRecords` on the processed row that stays).
`closing_due_unicast_plus` gives the unicast arrival over the carried relation too; a tick that
closes the row goes through `finish_open_after_closing_tick_plus`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickHeldFuture (tick_row_out_held_future_with_last)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue ClosingTickCloses
  closing_public_take_general lastAck_una_lt_max idle_close_control_guard
  closing_due_controlOnly closing_tick_closes_iff)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (PeerFinDeferredControl peerFin_public_take_general
  take_general_open_after_kept_tick_row take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoInputsResidual PeerFinGoPlusStep
  peerFinGoPlusStep_of_inputsResidual peerFin_arrival_plus)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open TcpLayerTopCloseArriveDuePlus

namespace TcpLayerTopRowsInvPlusArriveClosing

/-! ## Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus` -/

section ClosingDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Post-kept-tick `CLOSING` / `LAST-ACK` arrival handler over `RowsInvPlus`:**
discharges all arrival outcomes (`reset`, `nonProc`, `Go`, and `LAST-ACK -> CLOSED`) on the
post-tick host `(after1, cs1, l ++ events)` using `rowsPlus1 : RowsInvPlus` directly, with
**zero** `challengeCountOk`, **zero** `unaIssCrossingOffers`, and **zero** `lastAckFinAckedLog`. -/
theorem closing_due_kept_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after1 : Tcp M Bf Rn Rw Ow} {cT0 : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs1 : Nat → List (Inc Msg)}
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : DestinationUnicast b)
    (relS : TcpTopRel mem laws config key { s with rows := rows } l h)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce)
    (targetS : TargetsRow mem { s with rows := rows } b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final))
    (hstep : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (htick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after1))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after1 i)
    (curSlot : SlotSome mem after1 i cT0)
    (curState : cT0.state = row.state)
    (rel1 : TcpTopRel mem laws config key after1 (l ++ events) h)
    (reads1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs1)
    (rowsPlus1 : RowsInvPlus mem laws config key after1 cs1 (l ++ events))
    (nb1 : NotBeforeInv mem laws after1 cs1 (l ++ events))
    (due1 : DueInv mem laws after1 cs1 (l ++ events))
    (at1 : (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (on1 : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs) :
    ArriveObl mem laws config key s l h now b ∧
      (TcpLayerTopRowsInvPlusArriveOpenData.OpenGoRowRecords →
        ArriveOblPlus mem laws config key s l h now b) := by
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
  -- Extract `cT0.now = now1`, `cT0.ends = row.ends`, and `rowTick cT0 now1 = ok cT0`
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := (IsCloseOrOpenState.of_closing state).four
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).keep_alive_from
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).last_heard
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).outstanding_since
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).rto_max
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).rto_min
  have := ((TcpLayerTopInv.RowSlotWf.connected hwfA) h4tA).una_since
  have a17 := (hwfA.connected h4tA).config_valid
  have a18 := (hwfA.connected h4tA).estimate_bounded
  have a26 := (hwfA.connected h4tA).congestion_wf
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (IsCloseOrOpenState.of_closing state).ne_synReceived
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max now.val start.clock.val := effNow_val start now
    omega
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot (IsCloseOrOpenState.of_closing state).ne_timeWait).2
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false :=
    fun r' => (IsCloseOrOpenState.of_closing state).backToListen_false r'.state
  have state1 : cT0.state = .Closing ∨ cT0.state = .LastAck := curState ▸ state
  have h4t1 : HasFourTuple cT0.state := (IsCloseOrOpenState.of_closing state1).four
  have ⟨hnow1, hends1, hrowTick1, hrtoFar1⟩ :
      cT0.now = now1 ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 ∧
      (now1 = seq.FAR → cT0.timers.retransmit = seq.FAR) := by
    by_cases hdue1 : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
    · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue1, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      have hcTeq : cT = cT0 := Option.some.inj (ok_inj hcur)
      subst cT
      have premA : TcpLayerTopCloseArriveClosingDueSurvive.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingDueSurvive.TickPremises cT0 :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 curSlot) h4t1
      have htick_raw : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 = ok cT0 :=
        (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row now1).symm.trans htc
      obtain ⟨hnow1', hrowTick1'⟩ := TcpLayerTopCloseArriveClosingDueSurvive.rowTick_after_tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row cT0 now1 premA prem1 state hleA hwakeA hdue1 htick_raw curState
      obtain ⟨-, hset⟩ := TcpLayerTopCloseArriveClosingDueSurvive.tick_settles
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row cT0 now1 premA state hleA hwakeA hdue1 htick_raw curState
      exact ⟨hnow1', hendsT, hrowTick1',
        fun hn => TcpLayerTopRowsInvPlusArriveOpenData.far_of_not_reached hn hset.2.2.2.1⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨-, h0⟩)
          · exact hdue1 h0
          · rw [htwA] at h0; cases h0
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      rw [hbl_row rowNow] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some rowNow)) i = ok (some rowNow)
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
        exact hdue1 ⟨h0.1, h0.2⟩
      refine ⟨hnow_eq, rfl, ?_,
        fun hn => TcpLayerTopRowsInvPlusArriveOpenData.retransmit_far_of_wake hn hwakeA hdue1⟩
      unfold TcpLayerTopDataGeneralRowWith.rowTick
      dsimp only
      rw [hcond]
      simp [hng]
  -- Extract segment, record, and `RowRecords` facts on `(after1, cs1, L1, cT0)`
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = now1.val := by
    have hclock : after1.clock.val = (tcpHostForm config.receive_bytes key).latest L1 :=
      rel1.clock_inv.clock_eq
    unfold Machines.Rfc.clock
    rw [← hclock, hclk1]
    exact Nat.max_self _
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨inc, hlast, hmatch, _⟩ := ((rows1.slot_wf i cT0 curSlot).connected h4t1).matched
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec1 : RowRecords (runsLaw laws) cT0 inc := (rowsPlus1.2 i cT0 curSlot).last inc hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec1.2.1 h4t1
  have hst6 : cT0.state = .Established ∨ cT0.state = .FinWait1 ∨ cT0.state = .FinWait2 ∨
      cT0.state = .CloseWait ∨ cT0.state = .Closing ∨ cT0.state = .LastAck :=
    state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inl hcl)))))
      (fun hla => .inr (.inr (.inr (.inr (.inr hla)))))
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
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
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
  have hce_back : arv.ce = true → cT0.agreed.ecn = .On →
      (if sackUsed cT0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true := by
    intro hc hon
    change dgCeBit dg = true at hc
    have hused : sackUsed cT0 decoded sg (dgCeBit dg) = true := by
      unfold sackUsed; simp [hc, hon]
    simp only [hused, ↓reduceIte]; exact hc
  have hsync1 : TcpLayerTopCloseArriveTotal.SyncState cT0.state :=
    state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inl hcl)))))
      (fun hla => .inr (.inr (.inr (.inr (.inr hla)))))
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) cT0 sg bytes
    (runSack cT0 decoded sg (dgCeBit dg)) (runSackLen cT0 decoded sg (dgCeBit dg))
    (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    hsync1 hwf1 (rows1.cold_mask_sound _ _ curSlot) (by omega) (by omega)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends hrowTick1
    (state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inr (.inl hcl))))))
      (fun hla => .inr (.inr (.inr (.inr (.inr (.inr hla))))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (close_state_ne state1).2.1)
    (Or.inl (close_state_ne state1).2.2.1)
    (IsCloseOrOpenState.of_closing state1).ne_synReceived
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr, hroute]; exact hrun
  have outcome := TcpLayerTopRowsInvPlusArriveOpenData.classify_general_plus config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hrun
  -- one finisher for the plain relation and the carried one
  have finish : ∀ (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
      (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      Rel afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes key).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes key) L1 es' now1.val now1.val →
      TcpLayerTopArriveOver.ArriveOblOver mem config key Rel s l h now b := by
    intro Rel afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ htake, trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        Rel afterF (l ++ (events ++ es')) (h ++ [.below b]))
    · intro ev hev te hte
      rcases List.mem_append.mp hev with hm | hm
      · exact (at1 ev hm te hte).trans hnow1_t
      · exact (hatF ev hm te hte).trans hnow1_t
    · intro hrec
      rw [← hnow1_t] at hrec ⊢
      simpa only [L1, List.append_assoc] using honF (on1 hrec)
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg bytes _ _ _ _ final hrun hrst'
    have hns : cT0.incarnation.state ≠ conn.State.SynReceived :=
      (IsCloseOrOpenState.of_closing state1).ne_synReceived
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
      rw [hpos] at hp; obtain rfl := ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
        bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
        (Or.inl rfl)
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
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow1] at hchallenge
    have hwf := rows1.slot_wf i cT0 curSlot
    have hnr : cT0.reset = conn.Reset.None := rows1.live_no_reset i cT0 curSlot (close_state_ne state1).1
    let afterR : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := true || after1.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_with (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (close_state_ne state1).2.1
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
      hwf.challenge_le rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.recv_ring) (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨⟨hR1, hAt, hOT⟩, stepR⟩ := H
    rw [hL1] at hR1 hAt hOT stepR
    have recR := TcpLayerTopRowsInvPlusClose.arrive_reset_recordsStep (s' := afterR) hcount hotherF curSlot hrowF rfl stepR
    exact ⟨finish (TcpTopRel mem laws config key) afterR _ htake hR1 hAt hOT,
      fun _ => finish (TcpTopInvPlus mem laws config key) afterR _ htake
        (TcpTopInvPlus.of_step hR1 recR rowsPlus1.2) hAt hOT⟩
  | nonProc act throttled _ hact hrecvN hrowN hece_eq hchal_sync hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
        bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
        (Or.inr ⟨(close_state_ne state1).1, (close_state_ne state1).2.2.2⟩)
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle cT0 now1.val (tcpOcts bytes.val) arv
      act false rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv act false rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => (hthrottle ht).2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (IsCloseOrOpenState.of_closing state1).ne_synSent
    have hts' : cT0.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat cT0.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat cT0.last_ack_sent.val ∧
          tc.lastRecordMs = cT0.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs < cT0.now.val - cT0.recv_cold.ts_recent_at.val) ∧
          cT0.last_ack_sent.val ≤ cT0.recv.next.val ∧
          cT0.recv.edge.val - cT0.last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔ ece = true := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx,
        Bool.false_eq_true, ↓reduceIte, show (act == .process) = false by simpa using hne,
        Bool.and_false]
      rw [show ece = cT0.ecn.ece_owed from hece_eq]
      exact (hmatch.ecn_sync h4t1).2.2.2.1
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).reports.pending ||
        after1.reports_owed }
    have hrepN : afterN.reports_owed =
        (after1.reports_owed || cT0.reports.pending || cT0.reports.pending) := by
      change (cT0.reports.pending || after1.reports_owed) =
        (after1.reports_owed || cT0.reports.pending || cT0.reports.pending)
      cases cT0.reports.pending <;> cases after1.reports_owed <;> rfl
    obtain ⟨hR1, hAt, hOT, recN⟩ := TcpLayerTopRowsInvPlusArriveOpenData.arrive_nonProcess_step_records
      (x := xN) (m := m) (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot (IsCloseOrOpenState.of_closing state1) hcs_eq hmatch
      hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm (congrArg UScalar.val hnow1).symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl hrepN rfl rfl rfl hcount hotherF hrowF
      hece_eq hrowN.challenge_le hchal_sync
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
      hrowN.deferred hrowN.cold hrowN.owes_mono hrowN.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece' hrowN.limited hrowN.iw
    rw [hL1] at hAt hOT
    exact ⟨finish (TcpTopRel mem laws config key) afterN _ htake hR1 hAt hOT,
      fun _ => finish (TcpTopInvPlus mem laws config key) afterN _ htake
        (TcpTopInvPlus.of_step hR1 recN rowsPlus1.2) hAt hOT⟩
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, _⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 after1.rows i
      have hcurSlot2 := curSlot
      obtain ⟨-, -, -, hr1⟩ := hcurSlot2
      rw [hr1] at erow'; obtain rfl := ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { after1 with
        rows := back' (some final)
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
      let go : CloseGoStep := TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
        go (m := m) rel1 reads1 rowsPlus1 nb1 due1 curSlot
          state1 hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hce' hce_back hnet_pair
          hloc_a.symm
          hloc_port hrem_port (by simp [arv, dgArrival])
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
          hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
          (TcpLayerTopCloseArriveClosingGo.runSack_arg cT0 decoded sg (dgCeBit dg) (by
            have h1 := TcpLayerArrive.has_ack sg.flags
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
            exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hflags.2.2)))
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out
        (hss := Or.inl (by rcases state1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1))
        rel1 reads1
        rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
        (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
        rfl rfl rfl ecount' hother' hat'
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
        TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
          bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
          (Or.inr ⟨hout.not_closed, hout.not_listen⟩)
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
      refine ⟨finish (TcpTopRel mem laws config key) afterP esP htake relA atS' onS', fun goRecords => ?_⟩
      obtain ⟨relS'', -, -, stepS'⟩ := TcpLayerTopRowsInvPlusArriveOpenData.arrive_process_step_records_of_out
        (hss := Or.inl (by rcases state1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1))
        rel1 reads1 rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
        (fun oldRec => goRecords (net := netSwap (TcpSegmentRfc.netOf net)) (netR := net) (decoded := decoded)
          rel1 reads1 rows1 nb1 due1 curSlot (IsCloseOrOpenState.of_closing state1) hcs_eq hmatch oldRec
          (fun hn _ => hrtoFar1 (hnow1.symm.trans hn)) env hgo hrun hsr hflags hverd hact (by omega)
          hrep (TcpLayerTopCloseArriveClosingGo.runSack_arg cT0 decoded sg (dgCeBit dg) (by
            have h1 := TcpLayerArrive.has_ack sg.flags
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
            exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hflags.2.2))) hout)
        (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
        rfl rfl rfl ecount' hother' hat'
      exact finish (TcpTopInvPlus mem laws config key) afterP esP htake
        (TcpLayerTopDataArriveQuietInputs.tcpTopInvPlus_of_obsEq hobs'
          (TcpTopInvPlus.of_step relS'' stepS' rowsPlus1.2)) atS' onS'
    · -- `step ≠ .Go`: only reachable when `cT0.state = .LastAck` and our FIN is ACKed -> `CLOSED`.
      have hU2 : cT0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : cT0.send.max.val - cT0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) cT0 sg (runSack cT0 decoded sg (dgCeBit dg))
          (runSackLen cT0 decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'
      obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, afterFin⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match cT0.send.fin with
        | .Sent at' => decide ((if cT0.send.una.val < ack.val then ack.val else cT0.send.una.val) > at'.val)
        | _ => false) = true
      · rcases state1 with hcl | hla
        · exact absurd ((afterFin.2 finished).2.1 hcl).1 hstepGo
        · have hclosed := (afterFin.2 finished).2.2.1 hla
          have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
          have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
          have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
            rw [← hfl]; exact hflags.1
          have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
            rw [← hfl]; exact hflags.2.1
          have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
            rw [← hfl]; exact hflags.2.2
          obtain ⟨hmiss, hpass⟩ := TcpLayerTopCloseArriveClosingArms.lastAck_closed_run_checks
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            cT0 sg bytes _ _ _ .None final hla hrun hrst_f hfinal_st env.next_lim htext
          have hfin_at : ∃ at' : U64, cT0.send.fin = conn.Fin.Sent at' ∧
              at'.val < (if cT0.send.una.val < ack.val then ack.val else cT0.send.una.val) := by
            cases hf : cT0.send.fin with
            | Sent at' => rw [hf] at finished; exact ⟨at', rfl, of_decide_eq_true finished⟩
            | None => rw [hf] at finished; simp at finished
            | Queued => rw [hf] at finished; simp at finished
          -- Build `SelectedCloseArrival` and `ActiveRowInc` on `after1` for `lastAck_finAckedLog_of_run`
          have hfind1 : Tcp.find_for mem after1 net decoded.fields.source_port
              decoded.fields.destination_port = ok (some i) :=
            TcpLayerTopCloseArriveClosingDueSurvive.find_for_after_same_ends rows1 hslot h4tA
              curSlot h4t1 hends1 hfind
          have hfin_target : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) := by
            obtain ⟨p', d', a', z', n', bs', dec', sy', hb', ha', hn', hd', hdec', _, _, _, _, hf'⟩ := targetS
            rw [hb_eq] at hb'; cases hb'
            rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
            rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
            rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
            rw [hdec] at hdec'
            injection (Result.ok_injective hdec') with hdd; subst hdd
            exact hf'
          have htarget1 : TargetsRow mem after1 b i cT0 hasFin :=
            ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec,
              hsy, hign, hfind1, curSlot, hfin_target⟩
          have hact1 : ActiveRowInc mem laws after1 cs1 L1 i cT0 inc :=
            ⟨curSlot, (close_state_ne (.inr hla)).1, hlast, hmatch⟩
          have hsel1 : SelectedCloseArrival mem laws config key after1 L1 b i cT0 hasFin :=
            ⟨htarget1, ⟨cs1, inc, reads1, rows1, nb1, due1, hact1⟩⟩
          have harr_clk1 : arrivalClock after1 now1 = now1 := by
            unfold arrivalClock; rw [hclk1]; simp
          have hrun_fin : TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem cT0 decoded sg bytes
              (dgCeBit dg) (arrivalClock after1 now1) := by
            have hrow_eq : ({ cT0 with now := arrivalClock after1 now1 } : conn.Conn Bf Rn) = cT0 := by
              rw [harr_clk1, ← hnow1]
            refine ⟨hrst_f, hmiss, by simpa only [hrow_eq] using hpass, hsyn_f, hack_f, ack, .None,
              final, hlift, ⟨hlo, hhi⟩, hfin_at, ?_⟩
            simpa only [hrow_eq, runSack, runSackLen] using hrun
          obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsEL, htrkL, hno1⟩ :=
            TcpLayerTopDataCloseDueCompose.lastAck_finAckedLog_of_run now1 b i cT0 hasFin rel1 hsel1
              hla cs1 inc reads1 hact1 dg src dst net bytes decoded sg segSpec harrival hrecv hrun_fin
          rw [harr_clk1] at hxt
          have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
          have hndL : Lookup.discardsIngress x.arrival = false := by rw [hxarr]; exact hnd
          have hinc_mem : inc ∈ cs1 (slotRecordId i cT0) := by
            rw [hcs_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hiss_lo := (hwf1.connected h4t1).iss_min
          have hiss_una := (hwf1.connected h4t1).iss_le_una
          have huna_nxt := (hwf1.connected h4t1).una_le_next
          have hnxt_max := (hwf1.connected h4t1).next_le_max
          have hmax_lim := (hwf1.connected h4t1).max_lt_limit
          have hflight := (hwf1.connected h4t1).send_room
          have hmaxw := (hwf1.connected h4t1).max_window_limit
          have hfin_wf := (hwf1.connected h4t1).fin_sent
          have hmax_buf := rows1.send_max_le_buf i cT0 curSlot h4t1
          have huna_iss := (rows1.syn_una_iss_sync i cT0 curSlot h4t1).2
          have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
          have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          have hss := hmatch.state_sync h4t1
          rw [hla] at hss
          obtain ⟨-, -, hla_log, -⟩ := hss
          obtain ⟨rsL, hrsL, -, hfinDone, -, hpeerFin, -⟩ :=
            hmatch.rcv_sync h4t1 (IsCloseOrOpenState.of_closing (.inr hla)).ne_synSent
          have hdoneL : rsL.finDone = true := by
            rw [hfinDone, ← hpeerFin]
            have hla' := hla_log
            unfold lastAck at hla'
            simp only [Bool.and_eq_true] at hla'
            exact hla'.2
          obtain ⟨_, _, _, hev_inc⟩ :=
            (reads1.1 (slotRecordId i cT0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
          have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl]; exact hack_f
          have hlift_v : ack.val = TcpLayerAcceptable.lifted cT0.send.una.val sg.ack.val := by
            have spec := TcpLayerAcceptable.lift_seq_spec cT0.send.una sg.ack (by omega)
            rw [hlift] at spec
            simpa using spec
          obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
            TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla hev_inc hiss_una (by omega)
              (span_of_room hflight) hfin_wf hmax_buf huna_iss x sg.ack.val ack.val cT0.send.max_window.val
              hact_proc hack_x (by rw [hxs, hsr.ack]) (by have := sg.ack.hBounds; simpa using this)
              (by omega) hlift_v ⟨hlo, hhi⟩ hmaxw hfin_at
          have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
            (by
              intro e he; rw [List.mem_singleton] at he; subst he
              refine ⟨rfl, fun r hr => ?_⟩; cases hr; rw [hxs, hfl]; exact hsyn_f)
            (rows1.all_syns_ws (slotRecordId i cT0) hmatch.in_names inc hinc_mem)
          have hreset1 : cT0.reset = conn.Reset.None :=
            rows1.live_no_reset i cT0 curSlot (close_state_ne (.inr hla)).1
          have hwf_cT0 : TcpLayerTopCloseFrame.SlotWf laws config cs1 L1 i cT0 := rows1.slot_wf i cT0 curSlot
          have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i cT0 final now1 := by
            have hunsent1 := TcpLayerArrive.syn_ack_unsent_false
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              cT0 (.inl (IsCloseOrOpenState.of_closing (.inr hla)).ne_synReceived)
            obtain ⟨step0, ackRow0, hack0, hstop0, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              cT0 sg bytes _ _ _ .None final cT0 hrun hrst_f hunsent1 hmiss hpass ⟨hsyn_f, rfl⟩ hack_f
            obtain ⟨hdrop0, -, -, hcl0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
              laws config hwf_cT0 env hla hreset1 (now1 := now1) (by rw [hnow1]) hack0 hlift ⟨hlo, hhi⟩ hfin_at
            obtain ⟨-, hframe0⟩ := hstop0 (by rw [hdrop0]; exact arrive.Step.noConfusion)
            rw [hframe0]; exact hcl0
          obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
            TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
              bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot (.inr hla)
              harr (Or.inl hclose.state)
          obtain ⟨es, hrel', hat, htime, tupleL⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
            config key now1 b rel1 reads1 rows1 nb1 due1 hact1 hcs_eq hla (by rw [hclk1]) hL1.symm
            hb_eq haddr hnet hbytes
            hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
            hxt hxb hxarr hact_proc hndL hrsL hdoneL hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
            hrsEL htrkL hno1 hclose
          let afterT : Tcp M Bf Rn Rw Ow :=
            { after1 with rows := rows_final, reports_owed := final.reports.pending || after1.reports_owed }
          let afterS : Tcp M Bf Rn Rw Ow :=
            { after1 with clock := now1, rows := rows_final, reports_owed := true }
          have heq : afterT = afterS := by
            change ({ after1 with rows := rows_final, reports_owed := final.reports.pending || after1.reports_owed } : Tcp M Bf Rn Rw Ow) =
              ({ after1 with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
            simp only [hclose.reports, Bool.true_or]
            rw [← hclk1]
          rw [hL1] at hat htime
          have recL := TcpLayerTopRowsInvPlusClose.lastAck_close_recordsStep (s' := afterS) hcount hotherF curSlot hrowF
            hclose tupleL
          exact ⟨finish (TcpTopRel mem laws config key) afterT es htake (by rw [heq]; exact hrel') hat htime,
            fun _ => finish (TcpTopInvPlus mem laws config key) afterT es htake
              (by rw [heq]; exact TcpTopInvPlus.of_step hrel' recL rowsPlus1.2) hat htime⟩
      · exact absurd (afterFin.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

/-- **Full (quiet + due) unicast `CLOSING` / `LAST-ACK` arrival:** the plain obligation, and the
obligation over the carried relation given `OpenGoRowRecords`. Quiet and state-keeping due ticks
go through `closing_due_kept_plus`; closing ticks through `finish_open_after_closing_tick_plus`
(which needs no `OpenGoRowRecords`). -/
theorem closing_due_unicast_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    (unicast : DestinationUnicast b) :
    ArriveObl mem laws config key s l h now b ∧
      (TcpLayerTopRowsInvPlusArriveOpenData.OpenGoRowRecords →
        ArriveOblPlus mem laws config key s l h now b) := by
  have rel := relPlus.toRel
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  obtain ⟨cs, reads, rowsPlus, notBefore, dueBefore⟩ := relPlus.witness
  obtain ⟨net, bytes, sy, ce, rows, startRel, startRowsPlus, startNb, startDue, observed,
    startTarget, publicRun⟩ :=
    phase3_public_take_general_plus now b rel reads rowsPlus notBefore dueBefore
      selected.target (.inl (close_state_closing state)) unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  by_cases due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val
  · have hwakeStart : row.timers.wake.val ≤ (effNow start now).val ∧
        row.timers.wake.val < seq.FAR.val := due
    obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTime, onTime⟩ :=
      closing_due_tick_plus now startRel reads startRowsPlus startNb startDue startSlot state
        hwakeStart deferred
    cases closed with
    | true =>
      have currentClosed : current.state = .Closed := isClosed.mp rfl
      obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
          startNb startDue
      have steppedSlot : SlotSome mem (stepped start now) i row := by
        unfold SlotSome
        rw [show (stepped start now).rows = start.rows from sameRows]
        exact startSlot
      have closes : ClosingTickCloses row (effNow start now) :=
        (closing_tick_closes_iff steppedRel steppedSlot state tick).mp rfl
      have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
      have plus : ArriveOblPlus mem laws config key s l h now b := by
        refine TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus
          (start := start) (startNow := now) rel prepare
          offerRead four unicast ⟨rfl, rfl⟩
          startRel (TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv) observed
          startTarget (fun r final run => ⟨final, publicRun r final run, TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem final⟩)
          step tick frame currentSlot currentClosed keptPlus atTime onTime ?_
        intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
        obtain ⟨_, idle | ⟨_, _, outstanding, _⟩ | ⟨defDue, reached⟩⟩ := closes
        · rw [dec0] at dec'
          injection (Result.ok_injective dec') with sameDec
          subst sameDec
          exact closing_due_controlOnly (h := h) (proto := proto') startRel state
            (idle_close_control_guard startRel startSlot idle)
            addr' net' data' dec0 segOf' startFind startSlot noRst'
        · rw [dec0] at dec'
          injection (Result.ok_injective dec') with sameDec
          subst sameDec
          exact closing_due_controlOnly (h := h) (proto := proto') startRel state (.inl outstanding)
            addr' net' data' dec0 segOf' startFind startSlot noRst'
        · exact deferredControl defDue reached full proto' dg' net bytes decoded' seg'
            input' data' dec' segOf' noRst'
      exact ⟨plus.toArriveObl, fun _ => plus⟩
    | false =>
      have notClosed : current.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
      have sameState : current.state = row.state := stateOf.resolve_right notClosed
      exact (closing_due_kept_plus now b state unicast startRel observed startTarget publicRun
        step tick frame currentSlot sameState keptPlus.toRel keptReads keptRowsPlus keptNb keptDue
        atTime onTime closeGoInputs)
  · obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads, steppedRows,
      steppedNb, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
        startNb startDue
    rw [← clockTime] at atClock onTimeClock
    have steppedRec : RecordsInv laws (stepped start now) cs :=
      recordsInv_of_rows_eq startRowsPlus.2 sameRows
    have steppedSlot : SlotSome mem (stepped start now) i row := by
      unfold SlotSome
      rw [show (stepped start now).rows = start.rows from sameRows]
      exact startSlot
    obtain ⟨_, back, hrd, hmut⟩ := laws.rows.1 (stepped start now).rows i
    have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped start now).rows i =
        ok (some row, back) := by
      obtain ⟨_, _, _, hr⟩ := steppedSlot
      rw [hrd] at hr
      rw [hmut, ok_inj hr]
    let now1 : U64 := effNow start now
    let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
    have htwA : row.incarnation.tw_at_far = false :=
      (steppedNb.time_wait_only i row steppedSlot (IsCloseOrOpenState.of_closing state).ne_timeWait).2
    have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row0 := by
      unfold TickRun
      have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
        rintro (h0 | ⟨-, h0⟩)
        · exact due h0
        · rw [htwA] at h0; cases h0
      simp only [hnot, ↓reduceIte]; rfl
    let after1 : Tcp M Bf Rn Rw Ow :=
      raiseFlags row0 { stepped start now with rows := back (some row0) }
    have hcl_false : stateClosed row0.state = false := by
      rcases state with h0 | h0 <;> (change stateClosed row.state = false; rw [h0]; rfl)
    have htick : Tcp.tick_row_for_take mem (stepped start now) i now1 = ok (false, after1) := by
      rw [tick_row_for_take_spec mem (stepped start now) i now1 row row0 back hmut' hrun,
        (IsCloseOrOpenState.of_closing state).backToListen_false row0.state]
      simp only [Bool.false_eq_true, ↓reduceIte, hcl_false]; rfl
    have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row0) hmut'
    have frame : TickFrame mem (stepped start now) after1 i := tickFrame_of_slotUpdate hup rfl rfl
    have curSlot : SlotSome mem after1 i row0 := slotSome_of_slotUpdate hup steppedSlot
    have hle : row.now.val ≤ row0.now.val := by
      change row.now.val ≤ (if now1 > row.now then now1 else row.now).val
      split
      · rename_i hg; have : row.now.val < now1.val := hg; omega
      · exact le_refl _
    have hclk : row0.now.val ≤ (stepped start now).clock.val := by
      change (if now1 > row.now then now1 else row.now).val ≤ (stepped start now).clock.val
      have := steppedRel.clock_inv.row_now_le i row steppedSlot
      split
      · rw [sameClock]
      · exact this
    obtain ⟨rel1, rows1, nb1, due1⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records steppedRel steppedReads
        steppedRows steppedNb steppedDue steppedSlot hup
        TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hold => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hold hle hclk) hup.clock
          TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao)
    have rec1 : RecordsInv laws after1 cs :=
      TcpLayerTopDataArriveQuietInputs.recordsInv_of_now_bump steppedRec steppedSlot hle
        hup.count hup.other hup.at_row
    exact (closing_due_kept_plus now b state unicast startRel observed startTarget publicRun
      step htick frame curSlot rfl rel1 steppedReads ⟨rows1, rec1⟩ nb1 due1
      atClock onTimeClock closeGoInputs)

/-- **Full (quiet + due) `CLOSING` / `LAST-ACK` arrival over `TcpTopInvPlus`:**
discharges quiet ticks, closing ticks, and state-keeping due ticks from `TcpTopInvPlus`,
`prepare`, `TickDeferredPlusReceipt`,
`deferredControl`, and `CloseGoInputs` — eliminating `PrepareTotal`, `rowReads`,
`challengeCountOk`, `unaIssCrossingOffers`, `lastAckFinAckedLog`, `timerTickRecordInputs`,
and `timerTickDeferredReceipt`. -/
theorem closing_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))) :
    ArriveObl mem laws config key s l h now b :=
  arrive_close_transport now b relPlus.toRel
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩ fun unicast =>
      (closing_due_unicast_plus prepare closeGoInputs b relPlus selected state deferred
        deferredControl unicast).1

/-- **Full (quiet + due) `LAST-ACK` arrival over `TcpTopInvPlus`:**
requires **zero** `TickDeferredPlusReceipt` and **zero**
`deferredControl`, **zero** `PrepareTotal`, **zero** `rowReads`, **zero** `challengeCountOk`,
**zero** `unaIssCrossingOffers`, and **zero** `lastAckFinAckedLog`. -/
theorem lastAck_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck) :
    ArriveObl mem laws config key s l h now b :=
  have hslot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := selected.target
    exact hs
  have hlt : row.send.una.val < row.send.max.val := lastAck_una_lt_max relPlus.toRel hslot state
  closing_due_arrive_plus prepare closeGoInputs b relPlus selected (.inr state)
    (fun hnot => absurd hlt hnot)
    (fun hdef _ _ => absurd hlt (hdef.elim (fun d => d.2.2.2.2.1) (fun d => d.1.1.2.2.2.2.1)))

end ClosingDuePlus

#print axioms closing_due_kept_plus
#print axioms closing_due_unicast_plus
#print axioms closing_due_arrive_plus
#print axioms lastAck_due_arrive_plus

end TcpLayerTopRowsInvPlusArriveClosing
