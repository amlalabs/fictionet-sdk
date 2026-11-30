import TcpLayerTopHandshakeSynRecvDuePlusSentDue
import TcpLayerTopHandshakeSynRecvDuePlusObservers
import TcpLayerTopRowsInvPlusArriveSynRecvArms
import TcpLayerTopHandshakeSynRecvDispatch
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopHandshakeSynRecvGoFields
import TcpLayerTopHandshakeSynRecvGoHost
import TcpLayerTopHandshakeSynRecvDuePlusObservers
import TcpLayerTopHandshakeSynRecvDuePlusCalmTick
import TcpLayerTopHandshakeSynRecvDuePlusRtoBackoff
import TcpLayerTopHandshakeSynRecvDuePlusSavedTw
import TcpLayerTopHandshakeSynRecvDuePlusEcnRelease
import TcpLayerTopHandshakeSynRecvDuePlusSentDue
import TcpLayerTopHandshakeSynRecvDuePlusUnsentSteps
import TcpLayerTopHandshakeSynRecvDuePlusUnsentDue
import TcpLayerTopHandshakeSynRecvDuePlusArmTaken
import TcpLayerTopHandshakeSynRecvDuePlusOutcomeTaken
import TcpLayerTopHandshakeSynRecvDuePlusInputs
import TcpLayerTopHandshakeSynRecvDuePlusSelected
import TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet
import TcpLayerTopHandshakeSynRecvDuePlusUnsentArrive
import TcpLayerTopHandshakeSynRecvDuePlusConnected

/-! # Carried SYN-RECEIVED arrival, SYN,ACK sent, no timer due, no crossing awaited

Route 14 of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`
(plans/proof-shapes/matched-ack-row-recovery.md, rounds 20 and 21): the arms of
`TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome` over the carried
relation (`TakenArriveOblPlus`).

* `synRecv_arm_process_taken_plus`: the `process` arm. `synRecvProcArmTakenPlus_of_go`'s
  run, its host step `arrive_process_step_records_of_out`: the processed row's records
  come from the records premise (`goRecords`, the statement of
  `TcpLayerTopRowsInvPlusArriveSynRecvJoin.SynRecvGoRowRecords`), and the processed row is
  not SYN-RECEIVED (`synRecv_go_send`: SND.UNA moved past ISS, while a SYN-RECEIVED row
  has SND.UNA = ISS, `ProcRowOk.syn_una_iss_sync`), so `ReopenKept` holds.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus arrive_process_step_records_of_out)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet

open TcpLayerArrive (ok_inj)

/-- The statement of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.SynRecvGoRowRecords` (the Join
module imports this one and passes its own): the records of the processed SYN-RECEIVED row. -/
def GoRowRecords : Prop :=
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

/-! ## The processed ACK -/

/-- **Carried `process` arm** (see the module comment). The premises are
`TcpLayerTopHandshakeSynRecvDuePlus.SynRecvProcArmTakenPlus`'s, with `go` the native
run and `goRecords` the processed row's records. -/
theorem synRecv_arm_process_taken_plus {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep)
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
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hce_eq : segIn.facts.ce = ce)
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
    (hnc : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false)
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
    (hverd : rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs)
    (hflags : seg.header.flags.rst = false ∧ seg.header.flags.ack = true)
    (hact : ∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp))
    (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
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
      (step = .Go → reply = .None))
    (hseg : SegRel sg seg)
    -- The processed row's records.
    (goRecords : GoRowRecords) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hn : row.now.val ≤ eff.val := by
    rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  case neg =>
    exact absurd (TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem)
      { row with now := eff } hsr timedSlot sg sack sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS
  obtain rfl := hg hgoS
  -- A processed segment carries no SYN (RFC 5961 section 4: `.process` is never a SYN's).
  have hsyn : seg.header.flags.syn = false := by
    cases hs : seg.header.flags.syn with
    | false => rfl
    | true =>
      have hph : phase inc.agreed inc.proto = .synReceived := by
        rw [hm.phase_eq]; simp [rowPhase, hsr]
      have htw : timeWait inc.agreed inc.proto = false := by
        rw [(hm.state_sync hft).1]; simp [hsr]
      exact False.elim
        ((TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process
          (tcpLocalConfigOf config.receive_bytes key) rfl inc.agreed inc.proto
          (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            .process false [] none)
          hph htw (hact false [] none) hs hflags.1) rfl)
  obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm
    hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd
    hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
    hseg
  -- The processed row is not SYN-RECEIVED: SND.UNA moved past ISS (`synRecv_go_send`).
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have readsR := hRowsPlus.reads hslot hlastR
  have hm1 := TcpLayerTopTimersTickRfc.rmi_now_bump hm hn
  have hmem : inc ∈ cs (slotRecordId at_ row) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨_, _, _, htrL⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hrfin : ({ row with now := eff } : conn.Conn Bf Rn).recv.fin = false :=
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws)
      htrL.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hm1 hsr env.phase
  have hnoKept : ¬ TcpLayerArrive.KeptFin ({ row with now := eff } : conn.Conn Bf Rn) :=
    TcpLayerTopRowReads.noKeptFin_of_far ((readsR.syn_recv_fresh hsr).early_far)
  have hgv : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict ({ row with now := eff } : conn.Conn Bf Rn)
      seg := by
    cases hv : rxVerd ({ row with now := eff } : conn.Conn Bf Rn) seg with
    | accept => exact Or.inl hv
    | outsideWindow =>
      exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk
        config.receive_bytes key (Or.inr env.phase) env.time_wait eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival false [] none (hact false [] none) hv hflags.1 hsyn
        hflags.2⟩
    | rejectSendAck => exact absurd hv hverd.1
    | dropMissingTs => exact absurd hv hverd.2
  obtain ⟨c2a, hgoA, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_ack_go
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot sack sack_len h1 h2 h3 h4
  have hwfR := hRows.slot_wf at_ row hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hroomR, -⟩ := hwfR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hlo : 4294967296 ≤ row.recv.next.val := by
    have hc := env.recv_cycle
    have hi := env.recv_irs_nxt
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
    change seq.CYCLE.val ≤ row.recv.irs.val at hc
    change row.recv.irs.val ≤ row.recv.next.val at hi
    omega
  obtain ⟨ack', -, -, -, -, hiss', -, huna', hadv', -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c') hsr timedSlot hlo
      env.recv_win hwfR.2.2.2.2.2.2.2.1 hroomR
      (TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft))
      hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept F.text_fit hgoA hgen
  have hnotSr : c'.state ≠ .SynReceived := by
    intro hsr'
    have hft' : HasFourTuple c'.state := by rw [hsr']; trivial
    have hui' := (hout.ok.syn_una_iss_sync hft').1 (Or.inr hsr')
    have hui : row.send.una = row.send.iss := env.una_iss
    have e1 := congrArg UScalar.val hui'
    have e2 := congrArg UScalar.val hui
    have e3 := congrArg UScalar.val huna'
    have e4 := congrArg UScalar.val hiss'
    change row.send.una.val < ack'.val at hadv'
    change c'.send.iss.val = row.send.iss.val at e4
    omega
  have harr := htake_arr _ _
    (TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
  obtain ⟨_, hb, _, _, _, _⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
      hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
  obtain ⟨hR1, hAt, hOT, hstepRec⟩ :=
    arrive_process_step_records_of_out (b := .Upward (.Transport proto dg))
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
      (fun _ => goRecords F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq
        hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact
        ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl hseg
        ceHon q samp rest inc' urg hout)
      (ReopenKept.of_not_synReceived hnotSr)
  exact ⟨_, _, harr, TcpTopInvPlus.of_step hR1 hstepRec hRowsPlus.2, hAt, hOT⟩

/-! ## The classifier's outcome -/

/-- **Carried `synRecv_of_outcome`** on a sent row that awaits no crossing SYN,ACK: each
outcome by its carried arm. -/
theorem synRecv_of_outcome_plus {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The datagram and what the host reads of it.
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
    -- The row takes the segment.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The classifier's inputs and its reading of the row's run.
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
    (hO : Outcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    -- The native run of the processed ACK and its records.
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) (goRecords : GoRowRecords)
    -- The SYN,ACK was sent, the run marked no crossing SYN,ACK, and the SYN is not discarded.
    (hsent : row.send.iss.val < row.send.max.val)
    (hnotCross : ¬ TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome
      { row with now := eff } c' sg (arrOf srcA dstA segIn seg).arrival reply)
    (hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hchallenge := TcpLayerTopHandshakeSynRecvDuePlus.synRecv_challenge_of_rowsInvPlus hRowsPlus
    hslot hsr (by rw [hcs_nm]; simp) hm
  have hRows := hRowsPlus.rows
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]
    exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro x hx net' hn'
    rw [hnetI] at hn'
    obtain rfl := Option.some.inj hn'
    exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull
    cases wr with
    | false => exact hrw hfull
    | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hwithheld hcross =>
    subst hnone
    have checkedThrottle := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2 (fun hs => (hwithheld hs).2.2)
    exact TcpLayerTopRowsInvPlusArriveSynRecvArms.synRecv_arm_nonProc_taken_plus F hRel hR hRowsPlus
      hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen
      act ceHon throttled hact checkedThrottle hrecv hrow hece hreply hcross hsent hgen hsegrel
      hnotCross hdisc hwithheld
  | reset hnone hrecv _ _ _ _ hrow _ =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    exact TcpLayerTopRowsInvPlusArriveSynRecvArms.synRecv_arm_reset_taken_plus F hRel hR hRowsPlus
      hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen
      hrecv hcold hm0
  | toListenPassive hnone hrecv hpassive hnotw hrow _ =>
    subst hnone
    obtain ⟨final, es, run, rel', at', on', step⟩ :=
      TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_records F hRel hR hRows hNB hDue hslot
        hsr sendMax hpassive hnotw hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
        (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx])
        (hrecvAll hrecv) (by exact hrow)
    exact ⟨final, es, run, TcpTopInvPlus.of_step rel' step hRowsPlus.2, at', on'⟩
  | toListenRestore hnone hrecv hreopen hrow _ =>
    subst hnone
    obtain ⟨final, es, run, rel', step, at', on'⟩ :=
      TcpLayerTopHandshakeSynRecvArmListenRestore.arm_toListen_restore_records F hRel hR hRows hNB hDue
        hslot hsr hreopen hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
        (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx])
        (hrecvAll hrecv) hrow
    exact ⟨final, es, run, TcpTopInvPlus.of_step rel' step hRowsPlus.2, at', on'⟩
  | replyRst hreply hrecv _ hrow hack hrst0 hrange hcross =>
    subst hreply
    subst hrow
    -- The reset ring has room: the row would owe a reset, and the ring was not full with one.
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
      rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
      rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    exact TcpLayerTopRowsInvPlusArriveSynRecvArms.synRecv_arm_replyRst_taken_plus hRel F hsr hslot
      haddr hnet_of hbytes hsyns hce hunicast hbelow_eq hloc_eq hretRoute hseg_hdr hroom hR hRowsPlus
      hNB hDue hcs_nm hm hnetI env (by exact hopen) hrecv hack hcross
  | process hverd hflags hact hstep _ hcross =>
    exact synRecv_arm_process_taken_plus go F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq
      hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hcross hopen hce' hceOn hgen hverd
      hflags hact (by exact hstep) hsegrel goRecords

/-! ## The dispatch -/

/-- **The quiet sent dispatch over the carried relation**: `synRecv_dispatch_crossing` on a row
that awaits no crossing SYN,ACK, each arm carried. -/
theorem synRecv_sent_quiet_dispatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- `synRecv_front`'s premises.
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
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
    -- The datagram and the layer's reading of it.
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
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (pending : row.incarnation.send_cold.crossing ≠ .Awaited)
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) (goRecords : GoRowRecords) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec with hseg_def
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
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg
    srcA dstA net bytes syns ce segIn decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr
    hwake hrec_raw hseg_hdr hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  -- The host answers `Done` with the take's state.
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now proto dg haddr
      hnet_of hbytes hsyns hce ?_ (hbcast_eq.symm.trans hnot_broadcast)
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  -- The record's last log.
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  -- The row's reset check, read when the ring is full.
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
    exact TcpLayerTopRowsInvPlusFolds.synRecv_arm_untaken_plus F H hslot hsr hprep hfull
      hwr_ok hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · -- The row takes the segment: its run, read by the classifier.
    have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hslot hsr hgl hm
      hsent (hm.crossing_offers hft) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ends ce eff hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hrep := (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr hrep
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
    have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
      rw [hseg_hdr]
    obtain ⟨sack, sackLen, ce', hgen_eq, hce', hceOn⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ends ce eff hsr1 pending
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    have ordinary : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
        crossingSynAck inc.proto y = false := by
      intro y _
      cases initial : (ourSyns inc.proto).any (·.isInitialSyn) with
      | false => exact TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn y initial
      | true =>
        rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
          (hRowsPlus.reads hslot hgl).crossing_taken hsr initial pending]
        simp
    rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
      (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent
      (fun y hy _ _ _ hcs => absurd hcs (by rw [ordinary y hy]; decide)) hgen with
      ⟨classified, -⟩ | crossing
    · exact (synRecv_of_outcome_plus F H hR hRowsPlus hNB hDue hslot
        hsr sendMax hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr
        hloc_eq hret hbelow_eq hnet_pair htake_arr
        wr hrw hU env hseg hopen hce' hceOn hgen classified go goRecords hsent
        (fun crossing => pending crossing.awaited)
        hdisc).toArriveOblPlus
    · exact (pending crossing.awaited).elim

/-! ## Route 14 -/

/-- **Route 14** (`synRecv_sent_quiet_carried`): a matched SYN-RECEIVED transport arrival on a
row whose SYN,ACK was sent, with no timer due and no crossing SYN,ACK awaited, meets
`ArriveOblPlus` (`connected_synRecv_crossing_plus_joined`'s last branch over the carried
relation). -/
theorem synRecv_sent_quiet_route {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (goRecords : GoRowRecords)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (ignore : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (cond : row.send.iss.val < row.send.max.val ∧
      ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
      row.incarnation.send_cold.crossing ≠ .Awaited) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨sent, wake, pending⟩ := cond
  have rel := H.toRel
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now H)
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of
      TcpLayerTopHandshakeSynRecvDuePlus.synRecvGoStepSyn_discharge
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
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 := by
    obtain ⟨inc, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
    exact (hRowsPlus.reads selected last).synrecv_max state
  exact synRecv_sent_quiet_dispatch now proto dg src dst net bytes
    sy ce input decoded slot row H cs hR hRowsPlus hNB hDue
    network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute hprep sent sendMax pending hgo goRecords

#print axioms synRecv_arm_process_taken_plus
#print axioms synRecv_sent_quiet_route
#print axioms synRecv_of_outcome_plus
#print axioms synRecv_sent_quiet_dispatch

end TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet
