import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Restore
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.SynRecv.Due
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Route
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Close
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Challenge.Wire
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Row.Reads.Frame
/-! # TcpLayerTopHandshakeSynRecvDuePlus: SynRecvProcArmTakenPlus and its discharge from the go step -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowsInvPlusReturns
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! ## Section 7: `SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`, `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`, `synRecv_unsent_route_plus`, and `connected_synRecv_plus` -/

/-- Carried (`TcpTopInvPlus` / `RowsInvPlus`) counterpart of `SynRecvProcArmTaken`
for the `Outcome.process` arm on a post-tick quiet `SYN-RECEIVED` row. -/
def SynRecvProcArmTakenPlus : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopInvPlus mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    (row.incarnation.agreed.ecn = .On → ce' = ce) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
        c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None)) →
    -- the segment as the row reads it
    SegRel sg seg →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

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

/-- `SynRecvProcArmTakenPlus` from `SynRecvGoStep` (same proof as
`TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go`, returning
`TakenArriveObl` directly). -/
theorem synRecvProcArmTakenPlus_of_go
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) :
    SynRecvProcArmTakenPlus := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact hstep hseg
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  · obtain rfl := hg hgoS
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm
      hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd
      hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
      hseg
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    have harr := htake_arr _ _
      (TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
    obtain ⟨_, hb, _, _, _, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
        hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
    obtain ⟨hR1, hAt, hOT⟩ :=
      TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (b := .Upward (.Transport proto dg))
        hRel hR hRows hNB hDue hslot hft hcs_nm hm hb hout
        (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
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

#print axioms synRecvGoStepSyn_discharge

#print axioms synRecvProcArmTakenPlus_of_go

end TcpLayerTopHandshakeSynRecvDuePlus
