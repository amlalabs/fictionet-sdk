import TcpLayerTopRowsInvPlusArriveSynRecvArms
import TcpLayerTopRowsInvPlusArriveSynSentSteps

/-! # The carried SYN-RECEIVED due RTO backoff route (`TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff`)

Route 12 of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`: a sent
`SYN-RECEIVED` row whose wake is due, not idle-closed, retransmission timer due, R2 not hit.
The tick backs the RTO off (`synRecv_due_tick_plus`, branch 5); the row stays `SYN-RECEIVED`
and the arrival is classified on the ticked row, over the carried relation.

* `GoRecords`: the statement of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.SynRecvGoRowRecords`
  (the Join module imports this one, so it cannot be named here; the two are the same term).
* `procArmTakenPlus_of_go`: the carried `Outcome.process` arm
  (`synRecvProcArmTakenPlus_of_go` through `arrive_process_step_records_of_out`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus)
open TcpLayerTopTimersChosen (effNow)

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
open TcpLayerTopTimersChosen (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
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
open TcpLayerTopHandshakeSynRecvDuePlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff

/-- The statement of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.SynRecvGoRowRecords`. -/
def GoRecords : Prop :=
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
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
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
    -- The run as the classifier read it: `arrive_open_general_with` with the decoded SACK
    -- blocks and the CE bit it honors (`arrive_open_with_synReceived_spec`).
    (ce' = true → ce = true) →
    (row.incarnation.agreed.ecn = .On → ce' = ce) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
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
      step = .Go) →
    reply = .None →
    -- the segment as the row reads it
    TcpLayerTopDataGeneralRxBridge.SegRel sg seg →
    ∀ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (rest : List (CallsEv Msg))
      (inc' : Inc Msg) (urg : Option Nat),
    ProcOut mem laws config key
      ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed })
      cs l ((tcpHostForm config.receive_bytes key).clock l now) at_ row c' init inc
      (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .process ceHon q samp) segIn.ip rest inc' urg →
    RowRecords (runsLaw laws) c' inc'

/-- `SynRecvProcArmTakenPlus` over the carried relation (`TakenArriveOblPlus`). -/
def ProcArmTakenPlus : Prop :=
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
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))

/-- **The carried `Outcome.process` arm.** `synRecvProcArmTakenPlus_of_go` with the host
step through `arrive_process_step_records_of_out`: the processed row's records from
`GoRecords`, `ReopenKept` from `ProcRowOk.from_tw_clear`. -/
theorem procArmTakenPlus_of_go
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) (goRecords : GoRecords) :
    ProcArmTakenPlus := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact hstep hseg
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  · obtain rfl := hg hgoS
    have hstep' : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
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
        step = .Go := ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm
      hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd
      hflags hact hstep' rfl hseg
    have hrec := goRecords F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq
      hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact hstep'
      rfl hseg ceHon q samp rest inc' urg hout
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    have harr := htake_arr _ _
      (TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
    obtain ⟨_, hb, _, _, _, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
        hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
    obtain ⟨hR1, hAt, hOT, hstepR⟩ :=
      TcpLayerTopRowsInvPlusArriveSynRecv.arrive_process_step_records_of_out
        (b := .Upward (.Transport proto dg))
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
        (fun _ => hrec)
        (fun _ hftw => by rw [hout.ok.from_tw_clear] at hftw; cases hftw)
    exact ⟨_, _, harr, TcpTopInvPlus.of_step hR1 hstepR hRowsPlus.2, hAt, hOT⟩
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    exact absurd (TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem)
      { row with now := eff } hsr timedSlot sg sack sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The statement of `TcpLayerTopHandshakeSynRecvDuePlus.synRecv_of_outcome_taken_plus` over the
carried relation: the classifier's outcome on a sent `SYN-RECEIVED` row (no crossing SYN,ACK
taken) meets `TakenArriveOblPlus`. -/
def OutcomeTakenPlus : Prop :=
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
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
    eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
    (netSwap (netOf net)).localGroup) = false)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
    .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
    HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
    (if ce then Tcp.take_with_ce mem s net bytes syns true now
    else Tcp.take mem s net bytes syns now) = ok (r, s') →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
    Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
    ok (reply, c'))
    (hce' : ce' = true → ce = true)
    (hceOn : row.incarnation.agreed.ecn = .On → ce' = ce)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
    ok (reply, c'))
    (hO : TcpLayerTopHandshakeSynRecvClassifyEnv.Outcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
    { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
    (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply),
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))

/-- `TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingTaken` over the carried relation: a run
that marked the awaited crossing SYN,ACK, then `crossing_syn_ack`, meets `TakenArriveOblPlus`. -/
def CrossingTakenPlus : Prop :=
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
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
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
    TcpLayerTopRowReads.RowReads row inc →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) →
    network_of srcA dstA = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    syns_of dg = ok syns →
    ce_of net dg = ok ce →
    segIn.facts.ce = ce →
    (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false →
    seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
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
    SegRel sg seg →
    TcpSegmentRfc.Rep decoded.options seg.options →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1) →
    TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply →
    arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg decoded.options.window_scale = ok c' →
    (row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) →
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))

private theorem slot_row_eq {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

/-- **The backed-off row stays `SYN-RECEIVED`.** On a due sent `SYN-RECEIVED` row that the
tick neither idle-closes nor R2-ends while its retransmission timer is due, the tick is the
RTO backoff (`slot_step_backoff`), which keeps the row's state (`tick_rto_shape`). -/
theorem backoff_tick_state {s0 after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {slot : Usize} {row current : conn.Conn Bf Rn}
    {eff : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hRows : RowsInv mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hidle : ¬ ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff))
    (hret : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hr2 : ¬ RtoR2Hit row eff)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after))
    (hcur : SlotSome mem after slot current) :
    current.state = .SynReceived := by
  subst hclk
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB
    hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  obtain ⟨row1, _, _, _, hrun0, hmut, _, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot
      (Or.inl ⟨hwake.1, hwake.2⟩)
  obtain ⟨inc, hlast, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
  have hbranch : TickRtoBackoff row s0.clock :=
    ⟨hnotTw, ⟨hwake.1, hwake.2⟩, ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩, hret,
      houtstanding, hr2⟩
  obtain ⟨_, _, slot1, _⟩ := slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 htick
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, unchanged⟩ := tick_rto_shape _ _ _ _ hinv rfl hbranch hrun0
  rw [slot_row_eq hcur slot1, unchanged .state (by decide), hsr]

/-- **Route 12: the carried RTO backoff.** A matched transport arrival for a sent
`SYN-RECEIVED` row whose wake is due, not idle-closed, retransmission timer due and R2 not
hit: the tick backs the RTO off (`synRecv_due_tick_plus`, `backoff_tick_state`) and the
arrival on the ticked row is untaken (`synRecv_arm_untaken_plus`), the classifier's outcome
(`OutcomeTakenPlus`) or the marked crossing (`CrossingTakenPlus`), lifted back through the
tick (`arriveOblPlus_of_open_tick_owed_pos` / `_taken`). -/
theorem synRecv_due_backoff_route {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (outcomeTaken : OutcomeTakenPlus) (crossingTaken : CrossingTakenPlus)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake_le : row.timers.wake.val ≤ max now.val s.clock.val)
    (hwake_lt : row.timers.wake < seq.FAR)
    (hidle : ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) ∨ TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)))
    (hret : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hr2 : ¬ RtoR2Hit row (effNow s now)) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now := fun pos =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel pos
      (prepareTotal now H)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun H_after pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) H_after.toRel pos (prepareTotal (effNow s now) H_after)
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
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
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have tickInputs := TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel
    reads rowsPlus hslot
  have saved := fun opened sv pre prev inc stored log =>
    savedTwRecords_of_rowsInvPlus cs slot row sv pre prev inc reads rowsPlus hslot hsr opened stored log
  have hwake_eff : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR :=
    ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synRecv_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hsr hsent
      hwake_eff tickInputs saved
  have hcurSr : current.state = .SynReceived :=
    backoff_tick_state s0Rel s0Rows s0NB s0Due hs0_clk_eq hslot_s0 hsr hsent
      hwake_eff hidle hret hr2 htick hslot_after
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hR_after : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs' := by simpa only [events, List.append_assoc] using afterReads
  have hRowsPlus_after : RowsInvPlus mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := hRowsPlus_after.1
  have hNB_after : NotBeforeInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hDue_after : DueInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterDue
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
    synRecv_sent_controlOnly (proto := proto) rel hslot hsr hsent haddr hnet hbytes hdec hsg
      hfind notReset
  have hfour_s : HasFourTuple row.state := by rw [hsr]; trivial
  cases outcome with
  | closed _ hcl => rw [hcurSr] at hcl; cases hcl
  | listen _ hlis => rw [hcurSr] at hlis; cases hlis
  | timeWait _ htw => rw [hcurSr] at htw; cases htw
  | synRecv _ hsr1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_sr1 : HasFourTuple current.state := by rw [hsr1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_sr1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hsr1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hsr1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hnotWakeMax : ¬ (current.timers.wake.val ≤ max (effNow s now).val after.clock.val ∧
        current.timers.wake < seq.FAR) := by rw [hafter_clk, Nat.max_self]; exact hnotWake
    let metadata : CallsBelow Msg → Prop
      | .host (.segment source _ item) =>
          item.facts.returnRoute = none ∧
          item.facts.sourceUnspecified = unspecifiedSource source ∧
          item.facts.ce =
            (if dg.packet.val.length < 2 then false
             else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
               ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
             else (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
      | _ => True
    have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
      rw [← below]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
    have ceSpec := TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net haddr hnet)
    have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ok_inj (ceSpec.symm.trans ceRead)
    obtain ⟨eff', after0, after2, back2, sg', ends', F⟩ :=
      TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front (effNow s now) dg src dst net bytes sy ce
        input decoded wireSeg slot current hRel_after hnet hdec hsy hign hfind_after hslot_after hsr1
        hnotWakeMax hrec_raw hseg_hdr inputBytes sourceMatch (broadcast.trans hunicast) broadcast
        sourceValid pairNet
    have htake_arr_after : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem after net bytes sy true (effNow s now)
         else Tcp.take mem after net bytes sy (effNow s now)) = ok (r, s') →
        (tcpTakes mem).arrive after (effNow s now) (.Upward (.Transport proto dg)) = ok (.Done, s') := by
      intro r s' ht
      refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem after s'
        (effNow s now) proto dg haddr hnet hbytes hsy ceRead ?_ hunicast
      rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
    obtain ⟨inc', hgl', hm', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows_after hslot_after hfour_sr1
    obtain ⟨init', hcs_nm'⟩ := List.getLast?_eq_some_iff.mp hgl'
    have hwf' := (hRows_after.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour_sr1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hwf'.2.2.2.2.1
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.2.2.1 hwf'.2.2.2.1
      omega
    obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := by
      obtain ⟨b, hb, _⟩ :=
        TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
          mem after2 slot { current with now := eff' } sg' F.at2 hsr1 huna'
      exact ⟨b, hb⟩
    have hrw : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) →
        Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := fun _ => hwr_ok
    by_cases hU : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) ∧ wr = true
    · obtain ⟨hfull2, rfl⟩ := hU
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after2.owed_len = s.owed_len :=
          F.owed_len.trans (hframe.owed_len.trans hs0_owed_len)
        have howedEq : (owedLaw laws).view after2.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (F.owed.trans (hframe.owed.trans hs0_owed))
        have h1 := congrArg UScalar.val hfull2
        rw [Slice.len_val, hlenEq, howedEq] at h1
        rw [h1]; exact rel.clock_inv.owed_cap_pos
      have huntaken := TcpLayerTopRowsInvPlusFolds.synRecv_arm_untaken_plus F hPlus_after
        hslot_after hsr1 (prepareAfter hPlus_after) hfull2 hwr_ok hrec_raw hseg_hdr inputBytes
        below htake_arr_after
      have hnoRst' : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        have hflEq : sg'.flags = sg.flags := F.sg_fields.2.2.1.trans hsg_fl.symm
        rw [← hflEq]
        unfold Tcp.row_would_owe_reset at hwr_ok
        rw [F.at2, bind_ok] at hwr_ok
        dsimp only at hwr_ok
        rw [has_flag] at hwr_ok
        cases h0 : ((sg'.flags &&& arrive.RST) != 0#u8)
        · rfl
        · simp [h0] at hwr_ok
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare
        (hcontrol hnoRst') hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hPlus_after
        hAt hOT hpublic huntaken
    ·
      have hn' : current.now.val ≤ eff'.val := by
        rw [F.eff_eq]; exact Nat.le_trans (hRel_after.clock_inv.row_now_le slot current hslot_after)
          (Nat.le_max_right _ _)
      obtain ⟨rs', env'⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows_after hR_after
        hslot_after hsr1 hgl' hm' hsent1 (synRecv_crossingOffers_of_match hsr1 hm') eff' hn'
      have timedSlot' := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
        (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows_after hslot_after) hn'
      obtain ⟨reply', c'', hopen'⟩ :=
        TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
          { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 timedSlot'
          F.text_fit F.text_limit
      obtain ⟨hseq', hack', hflags', hwin', hurg', _, htext', hstamp'⟩ := F.sg_fields
      have hsegRel' := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg' bytes
        wireSeg (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
        hseq' hack' hflags' hwin' hurg' htext' hstamp' F.text_limit
      have hrecvR' : Received (netSwap (netOf net)) input.bytes
          (.accept (arrOf src dst input wireSeg).arrival.segment) := by
        rw [inputBytes]; exact received_swap _ _ _ hrec_raw
      have hdisc' : (discardsSyn (arrOf src dst input wireSeg).arrival ||
          ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
            (netSwap (netOf net)).localGroup)) = false := by
        rw [F.disc, Bool.false_or]
        have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
        rw [localUnicast, Bool.and_false]
      have htaken : TakenArriveOblPlus mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        by_cases hawaited : current.incarnation.send_cold.crossing = .Awaited
        · obtain ⟨sack, sackLen, ce', run, hce', hceOn⟩ :=
            TcpLayerTopHandshakeSynRecvAwaited.arrive_open_with_awaited_run
              (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
              (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
              (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
              (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
              { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 hawaited
          have splitRun := hopen'
          rw [run] at splitRun
          obtain ⟨c1, general, final⟩ := TcpLayerTopHandshakeSynRecvAwaited.awaited_split splitRun
          have mark : ∀ x : Rx, x.arrival = (arrOf src dst input wireSeg).arrival →
              x.d.verdict = rxVerd { current with now := eff' } (arrOf src dst input wireSeg).arrival.segment →
              x.d.action = .replyAck → c1.ack_owed = true → crossingSynAck inc'.proto x = true →
              ({ current with now := eff' } : conn.Conn Bf Rn).send_cold.crossing = .Awaited ∧
              seq.wire current.recv.irs = ok sg'.seq ∧
              (∃ ack, seq.lift_seq current.send.iss sg'.ack = ok ack ∧
                current.send.iss < ack ∧ ack ≤ current.send.max) := by
            intro x hx _ _ _ cross
            have reads := hRowsPlus_after.reads hslot_after hgl'
            have active := (reads.awaited_open hsr1 hawaited).1.1
            have hxseg : SegRel sg' x.seg := by
              show SegRel sg' x.arrival.segment
              rw [hx]; exact hsegRel'
            obtain ⟨peer, own⟩ :=
              reads.awaited_syns hsr1 active hawaited
            have unaIss := congrArg UScalar.val env'.una_iss
            have issUna := env'.send_iss_una
            have unaNext := env'.send_una_nxt
            have nextMax := env'.send_nxt_max
            have span := env'.send_span
            obtain ⟨irs, covering⟩ :=
              TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
                { current with now := eff' } inc'.proto sg' x hxseg cross (by omega)
                env'.send_max_lim (by omega) peer own
            exact ⟨hawaited, irs, covering⟩
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              mark general with ⟨classified, _⟩ | crossing
          · have noReopen : current.reopen.from_tw = true →
                current.incarnation.send_cold.crossing ≠ .Awaited :=
              (hRowsPlus_after.reads hslot_after hgl').reopened_settled hsr1
            have unmarked : c1.incarnation.send_cold.crossing ≠ .Arrived :=
              TcpLayerTopHandshakeSynRecvAwaited.outcome_unmarked
                (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
                (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
                (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
                (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
                (rb := config.receive_bytes) (key := key) (net := netSwap (netOf net))
                (c := { current with now := eff' }) (c1 := c1)
                (a := inc'.agreed) (p := inc'.proto) (rs := rs') (t := eff'.val)
                (bts := input.bytes) (arv := (arrOf src dst input wireSeg).arrival)
                (sg := sg') (bytes := bytes) (sack := sack) (sack_len := sackLen)
                (ce := ce') (reply := reply') hsegRel' hsr1 hawaited noReopen
                TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited general classified
            have rowEq := TcpLayerTopHandshakeSynRecvAwaited.unmarked_final final unmarked
            rw [rowEq] at hopen'
            exact outcomeTaken F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' hceOn general classified
          · exact crossingTaken
              F hPlus_after hR_after hRowsPlus_after hNB_after hDue_after hslot_after hsr1
              hcs_nm' hm' (hRowsPlus_after.reads hslot_after hgl')
              haddr hnet hbytes hsy ceRead ceEq hunicast (by rw [hseg_hdr]) inputLocal
              returnRoute below pairNet htake_arr_after wr hrw hU env' hsegRel'
              (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
              hopen' hce' general crossing final
              ⟨hm'.settings_reads.2.1, hm'.settings_reads.2.2,
                ((hRowsPlus_after.reads hslot_after hgl').challenge_sync hfour_sr1).2
                  config.receive_bytes key⟩
        ·
          obtain ⟨sack, sackLen, ce', hgen_eq, hce', hceOn⟩ :=
            TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 hawaited
          have hgen' : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } sg' bytes sack sackLen ce' = ok (reply', c'') := by
            rw [← hgen_eq]; exact hopen'
          have ordinary : ∀ y : Rx, y.arrival = (arrOf src dst input wireSeg).arrival →
              crossingSynAck inc'.proto y = false := by
            intro y _
            cases initial : (ourSyns inc'.proto).any (·.isInitialSyn) with
            | false => exact TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn y initial
            | true =>
              rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
                synRecv_crossingTaken_of_rowsInvPlus hRowsPlus_after hslot_after hsr1 hawaited hgl' initial]
              simp
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen' with
              ⟨classified, _⟩ | crossing
          ·
            exact outcomeTaken F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' hceOn hgen' classified
          · exact (hawaited crossing.awaited).elim
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
        heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hPlus_after hAt hOT hpublic htaken

end TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff
