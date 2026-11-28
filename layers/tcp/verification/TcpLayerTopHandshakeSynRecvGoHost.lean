import TcpLayerTopHandshakeSynRecvGoMatch
import TcpLayerTopCloseArrivePeerFinGoRow

/-! # The urgent report and the host-step clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoHost`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing";
sixth check, ESTABLISHED STATE: "If the URG bit is set, RCV.UP <-
max(RCV.UP,SEG.UP), and signal the user that the remote side has urgent data
if the urgent pointer (RCV.UP) is in advance of the data consumed".

`synRecv_go_host_clauses`: the two urgent-report clauses against the log
that `SynRecvGoInputs` names, for the urgent report the text stage makes
(`TcpLayerTopDataGeneralGoTextUrg.urgentReport`), on a segment without <FIN>
in the window (`TcpLayerTopDataGeneralGo.go_text_urgent_open`: the steps
before the text stage keep the receiving side, the urgent signal, the reports
and the receive buffer, as `synRecv_go_urgent_fields` reads them). The
premises are `synRecv_go_urgent_fields`'.

The host-step clauses (generation, ends, not CLOSED or LISTEN, the clock,
the deferred cold bit, the negative advice owed) and the processed row's
reports, for any segment past the ACK check, with or without <FIN>:

* `synRecv_ack_go`: the ACK stage answers `Go` and keeps them, the receiving
  side and the reports;
* `synRecv_go_host`: the whole run keeps the host fields and leaves a
  synchronized state (`TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`;
  the text stage keeps RCV.NXT at most the receive edge, so its closing
  `reset` does not run); its reports are the row's with the urgent report set
  (`UrgentSet`) when the run's report `urgentReport` is `some n`, and the
  row's when it is `none` (`note_urgent`, `arrive_note_urgent_exact_spec`).

The decision's queue (`ReceiveQueueOk`) is the first conjunct of
`synRecv_go_recv_fields`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvGoMatch

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoHost

/-- **The urgent report of the processed SYN-RECEIVED row** (see the module
comment). `hest1` is `synRecv_go_established`. -/
theorem synRecv_go_host_clauses {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : rxVerd c seg = .accept)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx}
    (hxseg : x.seg = seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    ∃ optUrg : Option Nat,
      -- the urgent report against the log
      (∀ n, optUrg = some n →
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (established inc.agreed (inc.proto ++ [.received x]) = true →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  -- The text stage and its urgent report (as `synRecv_go_urgent_fields`).
  obtain ⟨-, -, hst', h3, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, h2recv, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have h2rep := (synRecv_go_ack_timer state wf hfin0 hgo).2
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  obtain ⟨-, c3, c4, c5, c6, u, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, -, -,
    -, post, hu, hc'⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  obtain ⟨hc5s, hcold5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTail.pre_text_shape (c2 := c2) (isAcc := true) rfl
      (by rw [h2recv]; exact recvLimit) hc3 (fun _ => hc4a) (fun h => hc4b (h rfl))
      (fun _ => hc5a) hc5b
  have hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    rw [hcold5, h2cold]
  have hrep5 : c5.reports = c.reports := by
    rw [← h2rep, hc5s]
  have h5open : c5.state ≠ .Closed := by
    rw [h5st]; rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hok, hnew, -, -, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x)
      hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open post
      (by rw [hxseg]; exact hseg) hurgp hact hest1 hnxt (fun _ => ⟨u, hu, hc'⟩)
  exact ⟨TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg, hok, hnew⟩

#print axioms synRecv_go_host_clauses

/-! ## The host fields for any segment past the ACK check -/

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerTopCloseArrivePeerFinGoRow (Synced)

/-- **The ACK stage of a SYN-RECEIVED row whose ACK passes SND.UNA** (RFC 9293
section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA < SEG.ACK =<
SND.NXT, then enter ESTABLISHED state"): `arrive_ack_with` is `accept_ack` on
the row `synAckedRow` makes
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`), which
answers `Go` (`TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go`)
with a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that keeps the host
fields (`TextHostFrame`) and the receiving side, its cold mask sound. It
reads no FIN and no verdict. -/
theorem synRecv_ack_go {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    {sg : arrive.Seg} (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (ackLow : c.send.una.val - c.send.max_window.val ≤ ack.val) :
    ∃ c2 : conn.Conn B E,
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) ∧
      TextHostFrame c c2 ∧ ColdMaskSound c2 ∧
      (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
      c2.recv = c.recv ∧ c2.recv_cold = c.recv_cold ∧ c2.reports = c.reports := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack0, hlift0, -, -, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  -- The ACK the stage lifts is the run's.
  have e0 : ack0 = ack := TcpLayerArrive.ok_inj (hlift0.symm.trans hlift)
  rw [e0] at hadv0
  obtain ⟨w, mw, wl1, cm, -, -, -, cmDef, mask, hacc⟩ := hadv0 ackLow ackMax advancing
  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  -- `accept_ack` on the opened row answers `Go`.
  have goStep : step' = .Go :=
    TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem) c state wf sg sack
      sack_len w mw wl1 ack cm advancing ackMax mask run'
  subst goStep
  obtain ⟨sound2, deferred2, -, -, -, -, -, -, -, -, -, -, -, -, recv2, now2, ends2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, gen2,
    -, -, -, cold2, -, -, -, -, -, -, advice2,
    -, -, -, -, -, -, -, -, -, afterAck⟩ := core
  dsimp only at afterAck
  have state2 : next'.state = .Established ∨ next'.state = .FinWait1 ∨
      next'.state = .FinWait2 := by
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := afterAck.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  -- The deferred cold bit: `synAckedRow`'s refreshed mask keeps it, and `accept_ack` on a
  -- row that stays open keeps the opened row's.
  have def2 : (next'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [deferred2]
    have hncl : next'.state ≠ .Closed := by
      rcases state2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    cases h2s : next'.state with
    | Closed => exact absurd h2s hncl
    | _ => exact cmDef
  -- The reports: `accept_ack` keeps the opened row's in every case that answers `Go`, and
  -- `synAckedRow` keeps the row's.
  have rep2 : next'.reports = c.reports := by
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false => exact (afterAck.1 done).2.2.2.2.1
    | true =>
      rcases openedState with established | waiting
      · exact ((afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)).2.2.2.2.1
      · exact ((afterAck.2 done).1 waiting).2.2.2.2.2.1
  exact ⟨next', by rw [hacc]; exact run', ⟨gen2, ends2, now2, advice2, def2⟩, sound2, state2,
    recv2, cold2, rep2⟩

#print axioms synRecv_ack_go

/-- **The host fields of the processed SYN-RECEIVED row past the ACK check**, for
any segment the first check lets through (`GoVerdict`: acceptable, or the
zero-window allowance) without <RST> or <SYN>, with <ACK> past SND.UNA, with
or without <FIN> (RFC 9293 section 3.10.7.4): the ACK stage keeps them
(`synRecv_ack_go`); the steps up to the text stage keep them
(`TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text`); the text stage keeps
them and leaves a synchronized state
(`TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`), since it keeps RCV.NXT
at most the receive edge, below `seq.LIMIT`
(`TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec`), so its
closing `reset` does not run. The processed row is therefore neither CLOSED
nor LISTEN. -/
theorem synRecv_go_host {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (ackLow : c.send.una.val - c.send.max_window.val ≤ ack.val)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    TextHostFrame c c' ∧ c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
        TcpLayerTopDataGeneralGo.UrgentSet c c' n) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, hruns, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, irsCycle, irsNext, nxtEdge, hwnd, _, edgeLimit, _⟩ :=
    hConnected connected
  have cyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hlo : 4294967296 ≤ c.recv.next.val := by rw [← cyc]; exact irsCycle.trans irsNext
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit : c.recv.next.val < seq.LIMIT.val := nxtEdge.trans_lt edge
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have h := recvLimit
    rw [limit] at h
    exact h
  -- The flags as the run reads them.
  have hfl : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The checks before the SYN check passed (`GoVerdict`).
  have hv : rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c seg = false := by
    cases h0 : rxMissing c seg
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c seg = false := by
    cases h0 : rxPawsRej c seg
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false := by
    rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := by
    rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c seg = true := by
        cases h1 : rxInWin c seg
        · simp [rxVerd, hmiss, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg hlo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  -- The ACK stage.
  obtain ⟨c2, hgo, host2, sound2, state2, recv2, cold2, rep2⟩ :=
    synRecv_ack_go state wf sack sack_len hlift advancing ackMax ackLow
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  have finKept := TcpLayerArrive.arrive_ack_with_go_early_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  -- The rest of the run: the steps up to the text stage, the text stage, the final row.
  obtain ⟨step', c2', ackRun', -, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg bytes sack sack_len ce reply c' c hrun hr' hunsent hm' hpass ⟨hsyn', rfl⟩ hack'
  rw [hgo] at ackRun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun')
  obtain ⟨-, -, input, output, textRun, -, -, -, entered, finalState, -, finalRecv, -, -,
    finalFields, finalHost, -, -⟩ := tail rfl
  obtain ⟨-, -, -, inRecv, inState, inBuf, inEarly, inFields, inHost, inSound⟩ :=
    entered (by rw [recv2]; exact recvLimit)
  have inRecvC : input.recv = c.recv := inRecv.trans recv2
  have inBufC : input.recv_buffer = c.recv_buffer := inBuf.trans storage.1
  have inEarlyC : input.early = c.early := inEarly.trans storage.2
  have inFin : input.recv_cold.early_fin = c.recv_cold.early_fin :=
    (congrArg (fun z => z.1.1) inFields).trans finKept
  have inOpen : input.state = .Established ∨ input.state = .FinWait1 ∨
      input.state = .FinWait2 := by
    rw [inState]; exact state2
  have hskip : ∀ pos : U64, seq.lift_seq input.recv.next sg.seq = ok pos →
      input.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos liftRun
    have hb : input.recv.next.val < 2 ^ 62 := by rw [inRecvC]; exact hB2
    obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec input.recv.next sg.seq hb)
    rw [liftRun] at liftedRun
    obtain rfl := TcpLayerArrive.ok_inj liftedRun
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  have noKeptIn : ¬ TcpLayerArrive.KeptFin input := by
    change ¬ (input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val)
    rw [inRecvC, inFin]
    exact hnoKept
  -- The text stage keeps RCV.NXT at most the receive edge, below `seq.LIMIT`.
  obtain ⟨output', textRun', -, -, -, -, -, -, -, bounds, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) input sg bytes inOpen
      (by rw [inRecvC]; exact hrfin) (inSound sound2) (by rw [inBufC]; exact recvRing)
      (by rw [inEarlyC, inRecvC, inBufC]; exact hruns) (by rw [inRecvC]; exact nxtEdge)
      (by rw [inRecvC]; exact recvLimit) (by rw [inRecvC]; exact edge) hbytes hskip noKeptIn
      (by have := hseg.text_le; omega)
  rw [textRun] at textRun'
  obtain rfl := TcpLayerArrive.ok_inj textRun'
  have goodIn : Synced input.state = true := by
    rcases inOpen with h | h | h <;> simp [h, Synced]
  obtain ⟨textHost, goodOut, textUrg, textQuiet⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      textRun goodIn bounds.1
  have goodFinal : Synced c'.state = true := by rw [finalState]; exact goodOut
  obtain ⟨ncl, nls, -⟩ := TcpLayerTopCloseArrivePeerFinGoRow.synced_ne goodFinal
  -- The reports (RFC 9293 section 3.10.7.4, sixth check): the steps before the text stage
  -- keep the row's, the text stage queues the urgent report exactly when `note_urgent`
  -- signals (`urgentNotify`, read on the text stage's input, whose receiving side, receive
  -- buffer and urgent signal are the row's), and the final row keeps the text stage's.
  have inRep : input.reports = c.reports := (congrArg Prod.snd inFields).trans rep2
  have inSig : input.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled :=
    (congrArg (fun z => z.1.2.1) inFields).trans (congrArg conn.RecvCold.urgent_signaled cold2)
  have outRep : c'.reports = output.reports := congrArg Prod.snd finalFields
  have inFin : input.recv.fin = false := by rw [inRecvC]; exact hrfin
  have notifyEq : TcpLayerTopDataGeneralGoTextUrg.urgentNotify input sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
    simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, inRecvC, inBufC, inSig]
  have urgFlag : ((sg.flags &&& arrive.URG) != 0#u8) = (Flags.ofNat sg.flags.val).urg :=
    TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag (TcpLayerArrive.has_urg sg.flags)
  have repShape : (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports = { c.reports with urgent := true,
          urgent_remaining := c'.reports.urgent_remaining, pending := true }) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports) := by
    cases hu : (Flags.ofNat sg.flags.val).urg with
    | false =>
      have hnf : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false := by
        rw [← notifyEq]
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, urgFlag, hu, Bool.false_and]
      refine ⟨fun h0 => by rw [hnf] at h0; cases h0, fun _ => ?_⟩
      rw [outRep, textQuiet hu, inRep]
    | true =>
      obtain ⟨c1, hc1, out1⟩ := textUrg hu inFin inOpen
      obtain ⟨c1', hc1', -, -, -, -, hrep_t, hrep_f⟩ :=
        TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          input sg input.recv.next
          (by rw [inBufC]; have := recvRing.1; have := recvRing.2.1; omega)
          (by rw [inRecvC]; exact hB2)
      obtain rfl := TcpLayerArrive.ok_inj (hc1.symm.trans hc1')
      have key : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg =
          (decide (input.recv.next.val - (input.recv_buffer.len.val +
              if input.recv.fin = true then 1 else 0) <
            TcpLayerAcceptable.lifted input.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) &&
          (!input.recv_cold.urgent_signaled ||
            decide (input.recv.urgent.val <
              TcpLayerAcceptable.lifted input.recv.next.val
                ((sg.seq.val + sg.urgent.val) % 4294967296)))) := by
        rw [← notifyEq, inFin]
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, urgFlag, hu, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · rw [key] at ht
        rw [outRep, out1]
        exact (hrep_t ht).1.trans (by rw [inRep])
      · rw [key] at hf
        rw [outRep, out1, hrep_f hf, inRep]
  have hnone : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none →
      c'.reports = c.reports := by
    intro h0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · exact repShape.2 hn
    · rw [hn] at h0; simp at h0
  have hsome : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      TcpLayerTopDataGeneralGo.UrgentSet c c' n := by
    intro n h0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at h0
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hn] at h0; simp at h0
    · rw [hn] at h0
      simp at h0
      subst h0
      have e := repShape.1 hn
      unfold TcpLayerTopDataGeneralGo.UrgentSet
      exact ⟨(congrArg conn.Reports.pending e).trans rfl,
        (congrArg conn.Reports.close e).trans rfl, (congrArg conn.Reports.icmp e).trans rfl,
        (congrArg conn.Reports.r1 e).trans rfl, (congrArg conn.Reports.abandoned e).trans rfl,
        (congrArg conn.Reports.urgent e).trans rfl, rfl⟩
  exact ⟨((host2.trans inHost).trans textHost).trans finalHost, ncl, nls, hnone, hsome⟩

#print axioms synRecv_go_host

end TcpLayerTopHandshakeSynRecvGoHost
