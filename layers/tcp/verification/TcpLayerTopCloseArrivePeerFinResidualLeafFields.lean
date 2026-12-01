import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualPin

/-! # TcpLayerTopCloseArrivePeerFinResidual: the PeerFinGoLeafResidual fields the slices leave open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

/-! ## Section 4: Minimal `PeerFinGoLeafResidual` & Drop-in Assembly -/

section LeafResidual

/-- A row with keep-alive and user timeout off has no unanswered probes: the slot
invariant reads `idle = Off` as both off, and the row reads keep the probe count at
zero with keep-alive off (`RowReads.ka_off_probes`). -/
theorem peerFin_hpr_off {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (four : HasFourTuple c.state) (hrec : RowRecords (runsLaw laws) c inc) :
    c.idle = .Off → c.probes_unanswered = 0#u8 := by
  intro hid
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_iff, -⟩ := wf0
  exact hrec.2.1.ka_off_probes four (o_iff.mp hid).1

/-- **Minimal leaf residual for `PeerFinGoInputsResidual`**: replaces the monolithic 34-outer +
59-`RowMatchesInc` `ProcRowOk` obligations on `closeWait_dup`, `est_bare_adv`, `est_bare_same_ack`,
and `bare_in_order_fw` with only the narrow unproved leaf fields (`hpr_off` comes from
`peerFin_hpr_off` over the `RowRecords` premise). The reaction steps are proved in
`peerFinGoInputsResidual_of_leaf` (`peerFin_reaction_step_pinned`, `peerFin_est_bare_nonAdv_reaction`,
`peerFin_finWait2_reaction`), and the bare and duplicate FINs' `AdvReactionOk` by
`TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any`:
- `other_fin`: remaining peer-`<FIN>` `.Go` sub-cases, on a row keeping a FIN (`KeptFin c`): not a FIN taken in order on a row keeping none (`c'.recv.fin = true`, text or none, any URG), not a `CloseWait` duplicate. -/
structure PeerFinGoLeafResidual : Prop where
  /-- Remaining peer-`<FIN>` `.Go` sub-cases (not a FIN taken in order, not a `CloseWait`
  duplicate, not a FIN the run leaves untaken: `PeerFinUntakenCase`). The urgent
  report is the run's (`urgentReport c c' sg`); the reports it leaves (kept, or `UrgentSet`),
  both urgent clauses (`go_urgent_report_log`: the log after the receive is synchronized),
  the reactions at `now` of the pinned reaction list (`pin_facts`), their `ReactionStep`, the
  burst's `AdvReactionOk` and the decision's queue (`ReceiveQueueOk`,
  `TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue`)
  are proved in `peerFinGoInputsResidual_of_leaf`. The CE mark the decision honors is the
  run's (`ce`): the mark when honored, and honored on an accepted segment with ECN on. It is
  not `arv.ce && ecnOn c` for every verdict: under the zero-window allowance (`.outsideWindow`)
  the run ignores the mark (RFC 3168 section 6.1.5, `aogw_ce_untaken`), and a CE-marked FIN
  there leaves ECN-Echo off (`tests/peerfin_zero_window_ce.rs`), so `ceHonored = true` would
  turn `eceOn` on against the row. -/
  other_fin :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      arv.returnRoute = none →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
      ¬ ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
          c.recv.fin = false ∧ TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg ∧
          rxVerd c arv.segment = .accept ∧ c'.recv.fin = true ∧
          (established inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
              (sampOf c sg.stamps ack tv))]) ||
            ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true) →
      ¬ TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenCase c c' sg arv →
      ¬ TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinCase laws c c2 sg arv →
      TcpLayerArrive.KeptFin c →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
      let q : List UInt32 :=
        TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      ∃ ce : Bool, (ce = true → arv.ce = true) ∧
        (arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true) ∧
        let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
        let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        ProcRowOk mem laws config key s' l' at_ c' inc'

end LeafResidual

#print axioms peerFin_hpr_off

end TcpLayerTopCloseArrivePeerFinResidual
