import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match
/-! # The receive queue of a peer FIN segment on an open row (`TcpLayerTopCloseArrivePeerFinQueue`)

`peerFin_other_queue`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that
has not taken the peer's FIN, a segment with <FIN> past the ACK check
(`GoVerdict`) runs the receive tail; the decision queuing the positions the
processed row holds and the FIN it keeps meets `ReceiveQueueOk` (RFC 9293
section 3.10.7.4), by the row's kept FIN and the verdict:

* no FIN kept, accepted: `text_fin_queue`; the arrival finds the connection
  ready to move RCV.NXT, as the synchronized phase gives it
  (`ready_of_synchronized`: established after the arrival, or the peer's SYN
  and our FIN in the log);
* let through by the zero-window allowance: `text_fin_zero_queue` (no FIN is
  kept below an empty window);
* a FIN kept beyond RCV.NXT: `text_kept_fin_queue`, with the queue history of
  the connection log (`queue_history_of_reads`: every earlier received
  decision met `ReceiveQueueOk`, as the host log's reads require).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvEarlyAt)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinQueue

/-- A synchronized log is ready to move RCV.NXT on a received segment without
SYN: established after it, or the peer's SYN and our FIN in the log
(`receiveArrival`'s `ready`). -/
theorem ready_of_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (hph : phase a p = .synchronized) :
    (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true := by
  obtain ⟨hps, -, -, -, -, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  have hcase : established a p = true ∨ ((peerSyn p).isSome && (ourFinSeq p).isSome) = true := by
    unfold phase at hph
    by_cases h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    · exact Bool.or_eq_true_iff.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hph
      split at hph
      · cases hph
      · split at hph <;> cases hph
  rcases hcase with h | h
  · have hest : established a (p ++ [.received x]) = true := by
      unfold established at h ⊢
      rw [hps]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr
        ⟨h1, TcpLayerTopCloseArriveClosingGoMatch.synAcked_snoc_rx a p x h2⟩
    rw [hest, Bool.true_or]
  · rw [h, Bool.or_true]

/-- The host log's reads give the last connection log's queue history: every
received decision in it met `ReceiveQueueOk` against the log before it. -/
theorem queue_history_of_reads {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm : Nat} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads cfgOf secret tolPpm cfg log cs) (hnm : nm ∈ names log)
    (hcs : cs nm = init ++ [inc]) :
    ∀ before r after, inc.proto = before ++ .received r :: after →
      ReceiveQueueOk inc.agreed before r := by
  have hrec := hR.1 nm hnm
  rw [hcs] at hrec
  obtain ⟨net', -, -, htr⟩ :=
    hrec.2.2.2.2.2.2.2.2 inc (List.mem_append_right _ (List.mem_singleton_self _))
  have history : ValidTraceUntimed cfgOf secret net' tolPpm inc.agreed inc.proto := htr.2.2.2.2.1
  intro before r after hsplit
  have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
    rw [hsplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
    apply TcpProtoSpec.SendStream.withPrefix_append_mem
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history
  have valid : RecvOk net' (cfgOf secret) inc.agreed before r := (events _ seen).2.2.2.2.2.2
  exact valid.2.2.2.2.2.1

/-- **The decision's queue of a peer FIN segment past the ACK check** on an
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row (see the module comment). -/
theorem peerFin_other_queue {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed
      inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hvalid : ∀ before r after, inc.proto = before ++ .received r :: after →
      ReceiveQueueOk inc.agreed before r)
    (hrfin : c.recv.fin = false)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (recvRing : RingWf (bufLaw laws) c.recv_buffer)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (nxtEdge : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    {x : Rx}
    (hxseg : x.seg = seg)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList) :
    ReceiveQueueOk inc.agreed inc.proto x := by
  have hft : HasFourTuple c.state := by
    rcases hstate with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hstate with h | h | h <;> rw [h] <;> intro h0 <;> cases h0
  have hlo := env.next_lo
  have hwnd := env.wnd_le
  have recvLimit := env.next_lim
  have hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  obtain ⟨hcms2, h2recv, cold2, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws)
    env hgo
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
    hc6, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_any (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack hverd hrfin
      hbytes hgo hrun h2st h2recv (fun _ => hcms2)
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  have keptEq : keptPeerFin c' = keptPeerFin c6 := (congrArg keptPeerFin hc').trans rfl
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact h2st
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsE := hruns
  rw [hmin] at hrunsE
  obtain ⟨-, hcold5, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have hcms5 : ColdMaskSound c5 := h5sound hcms2
  have hu5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by rw [hcold5, cold2]
  have hcons5 : c5.recv_cold.consumed = c.recv_cold.consumed := by rw [hcold5, cold2]
  have hcg := TcpLayerTopDataGeneralGo.rx_clauses_congr (bufLaw laws) (runsLaw laws) h5recv hu5
    hcons5 h5fin h5buf h5early inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt (runsLaw laws) c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hearly5 : RecvEarlyAt (bufLaw laws) (runsLaw laws) c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
      (keptPeerFin c6).toList := by
    rw [hq, keptEq, hc']
  have hpeer := env.peer_syn
  have hfin5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  have hring5 : RingWf (bufLaw laws) c5.recv_buffer := by rw [h5buf]; exact recvRing
  have hruns5 : RunsInv (runsLaw laws) c5.early c5.recv.next.val c5.recv.edge.val := by
    rw [h5early, h5recv]; exact hrunsE
  have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
      ((bufLaw laws).view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
    rw [h5buf, h5recv]; exact hroom
  have hnot5 : ¬ inBoard (boardOf ((runsLaw laws).view c5.early.rows) c5.early.len)
      c5.recv.next.val := by
    rw [h5early, h5recv]; exact hnot
  have hseg' : SegRel sg x.seg := by rw [hxseg]; exact hseg
  have hsyn' : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hF' : x.seg.header.flags.fin = true := by rw [hxseg]; exact hfin
  rcases hverd with h0 | ⟨h0, hw0, -⟩
  · by_cases hk : TcpLayerArrive.KeptFin c
    · -- A FIN kept beyond RCV.NXT.
      have hk5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, h5fin]
        exact hk
      have hbacked : ∃ r ∈ boardOf ((runsLaw laws).view c5.early.rows) c5.early.len,
          r.2 = c5.recv_cold.early_fin.val := by
        obtain ⟨r, hr, hr2⟩ := hm.kept_fin_backed hft (by
          unfold keptPeerFin
          rw [ite_eq_left ⟨hrfin, hk.1, hk.2⟩]
          rfl)
        exact ⟨r, by rw [h5early]; exact hr, by rw [h5fin]; exact hr2⟩
      exact TcpLayerTopDataGeneralGoTextFin.text_kept_fin_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        hpeer hvalid hcms5 hring5 hruns5 hroom5 (by rw [h5recv]; exact hlo)
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
        hnot5 hrcv5 hearly5 hk5 hbacked hc6
    · have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, h5fin]
        exact hk
      exact TcpLayerTopDataGeneralGoTextFin.text_fin_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        hpeer (ready_of_synchronized _ _ _ hsyn' env.phase) hcms5 hring5 hruns5 hroom5
        (by rw [h5recv]; exact hlo) (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd)
        (by rw [h5recv]; exact edge) hnot5 hrcv5 hearly5 noKept5 hc6
  · -- Let through by the zero-window allowance.
    have hz : c5.recv.edge.val = c5.recv.next.val := by
      rw [h5recv]; unfold rxRcvWnd at hw0; omega
    have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      omega
    exact TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue (bufLaw laws) (runsLaw laws)
      (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
      (by rw [hacc, h0]; intro h; cases h) hq6 hz hcms5 hring5 hruns5 hroom5
      (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact edge) hnot5 hrcv5 noKept5 hc6

#print axioms peerFin_other_queue
#print axioms queue_history_of_reads
#print axioms ready_of_synchronized

end TcpLayerTopCloseArrivePeerFinQueue
