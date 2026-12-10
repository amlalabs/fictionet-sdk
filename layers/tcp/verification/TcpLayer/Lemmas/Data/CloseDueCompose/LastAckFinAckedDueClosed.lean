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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.Due
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Survive.TickTimed
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.LastAckCloseStep
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.LastAck.Row
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.CloseDueCompose.LastAckFinAckedLogOfRun
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.MatchesPeer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveClosingDueSurvive
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCloseDueCompose

variable {cookieKey : Option TcpCookieKey}

section Helpers

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- `R2RetryMatches` read directly from `TickRecordInputs`, since `R2Hit` and
`RtoR2Hit` are definitionally identical. -/
theorem r2RetryMatches_of_tickRecordInputs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key cookieKey s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (slot : SlotSome mem s i row) :
    R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now) :=
  fun hr2 => ((timerTickRecordInputs now rel reads slot).2.1 hr2).2 l

end Helpers

section LastAckClosed

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Due surviving `LAST-ACK` → `CLOSED` with `FinAckedLog` discharged
internally**: same proof as `lastAck_fin_acked_due` with `lastAck_finAckedLog_of_run`
called directly on `(rel1b, hR)` instead of taking an external `log` callback. -/
theorem lastAck_fin_acked_due_closed [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (hlaR : row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key cookieKey s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key cookieKey s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key cookieKey L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (row1 : conn.Conn Bf Rn)
    (hrun1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1)
    (acked0 : ∀ dg src dst net bytes decoded sg,
      DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row1 decoded sg bytes (dgCeBit dg) row1.now) :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hlaR
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [hlaR]; trivial
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (TcpLayerStepClock.stepped s now) := by
    have hrows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
      unfold TcpLayerStepClock.stepped; split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock, TcpLayerStepClock.stepped]
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key none s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock; rw [latestClock]
    have := TcpLayerStepClock.callTime_le now1
    omega
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨closed, s1b, row0, esR, backT, htk, -, hrun0, hs2, hrow0now, -, -, -, -, hslot1b,
      hclosed, -⟩ :=
    TcpLayerTopCloseArriveClosingDue.close_due_tick rel1 hslot1 state now1 rfl due
      (fun closed' s' htk' => (tickOut s1 L closed' s' rel1 hslot1 rfl htk').1)
  have hstate0 : row0.state = row.state := kept row0 hrun0
  have state0 : row0.state = .Closing ∨ row0.state = .LastAck := hstate0 ▸ state
  have hcl0 : closed = false := by
    cases closed with
    | false => rfl
    | true =>
      exfalso; have hc := hclosed.mp rfl; rw [hstate0] at hc; exact (close_state_ne state).1 hc
  subst hcl0
  have htk1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } i now1 = ok (false, s1b) := htk
  obtain ⟨esT, rel1b, atT, ownT, onT⟩ := (tickOut s1 L false s1b rel1 hslot1 rfl htk).2
  let L1 : List (CallsEv Msg) := L ++ esT
  have onT' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) L esT t t := by
    rw [← hnow1_t]; exact onT
  have hs1b_clk : s1b.clock = now1 := by rw [hs2]; rfl
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := rel1.witness
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue hRowsA hNbA hDueA
        hslot1) h4t
  have h4t0' : HasFourTuple row0.state := by rcases state0 with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨csB, -, hRowsB, hNbB, hDueB⟩ := rel1b.witness
  have prem0 : TcpLayerTopCloseArriveClosingTick.TickPremises row0 :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1b.clock_inv rel1b.host_queue hRowsB hNbB hDueB
        hslot1b) h4t0'
  have hwakeA := hNbA.timers_wake_eq i row hslot1
  have hleA : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have htickA : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } now1 = ok row0 := by
    unfold TickRun at hrun0
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte] at hrun0
    exact hrun0
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨-, htick⟩ := TcpLayerTopCloseArriveClosingTick.rowTick_after_tick
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if now1 > row.now then now1 else row.now } row0 now1 premA prem0 state hstepA
    hwakeA due htickA hstate0
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot1
  have a17 := (hwfA.connected h4t).config_valid
  have a18 := (hwfA.connected h4t).estimate_bounded
  have a26 := (hwfA.connected h4t).congestion_wf
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := by show row.state ≠ _; rw [hlaR]; exact conn.State.noConfusion
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) now1 hnsA
      hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hcT : cT = row0 := TcpLayerArrive.ok_inj (htc.symm.trans htickA)
  subst cT
  have hends0 : row0.ends = row.ends := hendsT
  have hdet : row1 = row0 := TcpLayerTopCloseArriveClosingDueSurvive.tickRun_det hrun1 hrun0
  subst row1
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t0'
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf i row0 hslot1b).connected h4t0).matched
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := by rw [← hends0]; exact hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hla0 : row0.state = .LastAck := hstate0.trans hlaR
  have hrun_fin : FinAckedRun mem row0 decoded sg bytes (dgCeBit dg) now1 := by
    rw [← hrow0now]; exact acked0 dg src dst net bytes decoded sg harrival
  have hrun_fin_copy := hrun_fin
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin_copy
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ :=
    TcpLayerTopCloseArriveClosingLastAck.decode_received_seg_facts hdec hseg
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  have hact : ActiveRowInc mem laws s1b cs L1 i row0 inc :=
    ⟨hslot1b, (close_state_ne state0).1, hlast, hmatch⟩
  have hinc_mem := List.mem_of_getLast? hlast
  have harr1b : arrivalClock s1b now1 = now1 := by
    exact (TcpLayerStepClock.effNow_of_le s1b now1 (by
      rw [hs1b_clk]; exact TcpLayerStepClock.callTime_le _)).trans hs1b_clk
  have hsel1b : SelectedCloseArrival mem laws config key none s1b L1 b i row0 hasFin := by
    obtain ⟨out, -⟩ := tickOut s1 L false s1b rel1 hslot1 rfl htk
    obtain ⟨_, _, _, _, frame1b, _, _, _, _, _⟩ := out
    have hfind_s1 : Tcp.find_for mem s1 net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) :=
      TcpLayerTopDataTake.find_for_congr mem s s1 net _ _ hsame.1 hsame.2 _ hfind
    have hfind_s1b : Tcp.find_for mem s1b net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) := by
      refine find_for_congr_match mem net _ _ frame1b.count ?_ hfind_s1
      intro j
      by_cases hj : j = i
      · subst hj
        obtain ⟨-, -, -, hr1b⟩ := hslot1b
        obtain ⟨-, -, -, hr1⟩ := hslot1
        refine Or.inr ⟨row0, row, hr1b, hr1, ?_⟩
        simp only [TcpEffect.matches_peer_eq]
        rw [show row0.incarnation.state = row.incarnation.state from hstate0,
          show row0.incarnation.ends = row.incarnation.ends from hends0]
        cases h : row.incarnation.state <;> simp [h] at hlaR ⊢
      · exact Or.inl (frame1b.other j hj)
    exact ⟨⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
        hign, hfind_s1b, hslot1b, hfin_eq⟩,
      ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩⟩
  obtain ⟨x, rsE, hxt0, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    lastAck_finAckedLog_of_run now1 b i row0 hasFin rel1b hsel1b hla0 cs inc hR hact
      dg src dst net bytes decoded sg segSpec harrival hrec_net
      (by rw [harr1b]; exact hrun_fin)
  have hxt : x.t = now1.val := hxt0.trans (congrArg UScalar.val harr1b)
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hwf0 := hRows.slot_wf i row0 hslot1b
  have hiss_lo := (hwf0.connected h4t0).iss_min
  have hiss_una := (hwf0.connected h4t0).iss_le_una
  have huna_nxt := (hwf0.connected h4t0).una_le_next
  have hnxt_max := (hwf0.connected h4t0).next_le_max
  have hmax_lim := (hwf0.connected h4t0).max_lt_limit
  have hflight := (hwf0.connected h4t0).send_room
  have hmaxw := (hwf0.connected h4t0).max_window_limit
  have hfin_wf := (hwf0.connected h4t0).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row0 hslot1b h4t0
  have huna_iss := (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [hla0] at h1 <;> cases h1
  have hiss_lt_max : row0.send.iss.val < row0.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch.phase_eq]; unfold rowPhase; rw [hla0]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hmatch.snd_sync h4t0 hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hmatch.state_sync h4t0
  rw [hla0] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row0.state ≠ .SynSent := by rw [hla0]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hmatch.rcv_sync h4t0 hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row0.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row0.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla0 hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row0.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin.window_range hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he; rw [List.mem_singleton] at he; subst he
      refine ⟨rfl, fun r hr => ?_⟩; cases hr; rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row0) hmatch.in_names inc hinc_mem)
  have hreset0 := hRows.live_no_reset i row0 hslot1b (by rw [hla0]; exact conn.State.noConfusion)
  have inactive0 : row0.state ≠ .SynReceived := by rw [hla0]; exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  have hrow0_eta : ({ row0 with now := now1 } : conn.Conn Bf Rn) = row0 := by rw [← hrow0now]
  rw [hrow0_eta] at hrun hchecks
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg bytes _ _ _ reply final row0 hrun hrst hunsent0 hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf0 env hla0 hreset0 (now1 := now1) (by rw [hrow0now]) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  subst hnone
  have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i row0 final now1 := by
    rw [hframe]; exact hclose0
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))))
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer row0 sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg (close_state_ne state0).2.1))
    (Or.inl (close_state_ne state0).2.2.1)
    (by change row0.state ≠ .SynReceived; rw [hla0]; exact conn.State.noConfusion)
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s1b.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg)
      (TcpEffect.rowSynOffer row0 sg) now1 =
        ok (.None, final) := by
    have hkey : s1b.key = s.key := by rw [hs2]; rfl
    rw [hkey, hrow, hroute]; exact hrun
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
    s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
    (Or.inl hclose.state)
  have hcLnow : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now = t := by
    have latestClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    have hle_t : Machines.callTime now ≤ t := by
      show Machines.callTime now ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
      unfold Machines.Rfc.clock; omega
    unfold Machines.Rfc.clock; rw [latestClock]
    omega
  have hcL1now : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L1 now = t := by
    have hat : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At
        ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now) esT := by
      rw [hcLnow, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (L ++ esT) now = t
    rw [clock_append_at hat, hcLnow]
  obtain ⟨es, hrel', hat, htime, -⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
    config key now b rel1b
    hR hRows hNb hDue hact hcs_eq hla0 (by rw [hs1b_clk]) (by rw [hcL1now]; exact hnow1_t)
    hb_eq haddr hnet hbytes
    hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  let afterT : Tcp M Bf Rn Rw Ow := { s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed }
  let afterS : Tcp M Bf Rn Rw Ow := { s1b with clock := now1, rows := rows_final, reports_owed := true }
  have heq : afterT = afterS := by
    show ({ s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed } : Tcp M Bf Rn Rw Ow) =
      ({ s1b with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
    simp only [hclose.reports, Bool.true_or]
    rw [← hs1b_clk]
  rw [hcL1now] at hat htime
  refine ⟨.Done, afterT, harrive_of afterT htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ es, ?_, ?_, ?_,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  · rw [heq]
    exact (by simpa only [L1, L, List.append_assoc] using hrel' :
      TcpTopRel mem laws config key none afterS (l ++ ([.clockTick t] ++ esT ++ es)) (h ++ [.below b]))
  · intro event member at' time
    rcases List.mem_append.mp member with inPre | inStep
    · rcases List.mem_append.mp inPre with inClock | inTick
      · exact atC event inClock at' time
      · exact (atT event inTick at' time).trans hnow1_t
    · exact hat event inStep at' time
  · intro recover
    simpa only [L1, L, List.append_assoc] using htime (onT' (onC recover))

end LastAckClosed

section DataStillDue

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Row-level processed-segment interface for Phase 2 (`hasFin = false`) open
data rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`), mirroring
`TcpLayerTopCloseArrivePeerFin.PeerFinGoStep`. -/
def OpenDataGoStep (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arv.segment.header.flags.fin = false →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c') →
    ∃ ceHon q samp rest inc' urg,
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey s' cs l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc x m rest inc' urg

/-- Factored `OpenDataGoInputs` for Phase 2 (`hasFin = false`) open data rows,
mirroring `TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs`. -/
def OpenDataGoInputs (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {netR : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arv.segment.header.flags.fin = false →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c') →
    ∃ (q : List UInt32) (samp : Option UInt32) (optRtt optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
      let es : List (Entry Msg) := TcpLayerTopDataGeneralGoAdvReact.burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        TcpLayerTopDataGeneralGoAdvReact.advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      (∀ ack tv, seq.lift_seq c.send.una sg.ack = ok ack →
        conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
        optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv) ∧
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
      TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x ∧
      (∀ n, optUrg = some n →
        phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
      TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net
        inc.agreed (entries inc.log) x m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, TcpLayerTopDataGeneralGoReact.Reaction e ∧ e.time = c.now.val) ∧
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key net inc.agreed
        inc.start.isReopened
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataGeneralGoAdvReact.burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n) ∧
      TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key cookieKey s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)

/-- Build `OpenDataGoStep` from `OpenDataGoInputs` through
`go_slice_reads_open_compatible` and `procOut_of_adv`. -/
theorem openDataGoStep_of_inputs [noCookie : NoCookieKey cookieKey] (inputs : (OpenDataGoInputs cookieKey)) : (OpenDataGoStep cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc hnc
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hlink, hrq, hsamp, hcompat,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok, est, hloss⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc
      hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
    hrel hR hRows hslot (open_data_state_ne hst).1 hcs_nm hmatch0
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) q samp (hact _ _ _) hrq hsamp
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible
    config.receive_bytes key net (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs)
    hR hRows.handOffs_complete hcs_nm env hmatch0 hcompat hla hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  obtain ⟨ack, hlift, -, -⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
    (by rw [← hbts]; exact hrecv) hrep
  have hsg_rst : (Flags.ofNat sg.flags.val).rst = false := by rw [← hseg.flags]; exact hrst
  have hsg_syn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have hsg_ack : (Flags.ofNat sg.flags.val).ack = true := by rw [← hseg.flags]; exact hack
  obtain ⟨s_agr, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hchecks hsg_syn hsg_ack hgo hrun hnc'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr]) (s_una ack hlift) (hlink ack tv hlift htv)
  exact ⟨arv.ce && ecnOn c, q, samp, _, _, optUrg,
    TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv (hloss := hloss)
      (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m)
      (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
      hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok est⟩

end DataStillDue

#print axioms r2RetryMatches_of_tickRecordInputs
#print axioms lastAck_fin_acked_due_closed
#print axioms openDataGoStep_of_inputs
end TcpLayerTopDataCloseDueCompose
