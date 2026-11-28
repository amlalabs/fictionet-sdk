import TcpLayerTopHandshakeSynRecvGoMatch

/-! # The urgent report and the host-step clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoHost`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing";
sixth check, ESTABLISHED STATE: "If the URG bit is set, RCV.UP <-
max(RCV.UP,SEG.UP), and signal the user that the remote side has urgent data
if the urgent pointer (RCV.UP) is in advance of the data consumed".

`synRecv_go_host_clauses`: the clauses `SynRecvGoInputs` names about the
processed row itself, for the urgent report `optUrg` the text stage makes
(`TcpLayerTopDataGeneralGoTextUrg.urgentReport`):

* the two urgent-report clauses against the log, and the reports with and
  without a report (`TcpLayerTopDataGeneralGo.go_text_urgent_open`: the steps
  before the text stage keep the receiving side, the urgent signal, the
  reports and the receive buffer, as `synRecv_go_urgent_fields` reads them);
* the host-step clauses: generation, ends, not CLOSED or LISTEN, the clock
  (`synRecv_go_keep`), the deferred cold bit (`synRecv_go_tail_rows`) and the
  negative advice owed (`synRecv_go_keep`).

The decision's queue (`ReceiveQueueOk`) is the first conjunct of
`synRecv_go_recv_fields`. The premises are `synRecv_go_urgent_fields`'.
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

/-- **The urgent report and the host-step clauses of the processed SYN-RECEIVED
row** (see the module comment). `hest1` is `synRecv_go_established`. -/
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
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
      -- the host-step clauses
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → TcpLayerTopDataGeneralGo.UrgentSet c c' n) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  -- What the processed row keeps, and its deferred bit.
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd
    hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hdef⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
      hnoKept hbytes hgo hrun
  have hnc' : c'.state ≠ .Closed := by
    rcases k.state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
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
  obtain ⟨hok, hnew, hnone, hsome, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x)
      hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open post
      (by rw [hxseg]; exact hseg) hurgp hact hest1 hnxt (fun _ => ⟨u, hu, hc'⟩)
  exact ⟨TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg, hok, hnew, k.generation, k.ends,
    hnc', hnl', k.now, hdef, k.negative_advice_owed, fun hn => (hnone hn).2, hsome⟩

#print axioms synRecv_go_host_clauses

end TcpLayerTopHandshakeSynRecvGoHost
