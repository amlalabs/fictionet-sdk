import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Log
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.AckSend
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


section Recv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc)
open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## The receive-side fields -/

/-- **A segment without <FIN> leaves no peer FIN kept** on the processed SYN-RECEIVED
row: the old row keeps none (`hnoKept`) and the text stage of a FIN-free segment
holds none (`arrive_text_nofin_open_bytes_with_fin_frame`). -/
theorem synRecv_go_kept_none {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    keptPeerFin c' = none := by
  have hst : c.state = .SynReceived := state
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨h2, -⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, p, c5, c6, -, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, hc6, -,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, h5fin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hruns' := hruns
  rw [hmin] at hruns'
  obtain ⟨c6', hrun6, -, hnk6, -⟩ :=
    TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame (bufLaw laws) (runsLaw laws)
      c5 (TcpLayerOldSyn.textSeg sg) bytes (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
      (TcpLayerOldSyn.textSeg_no_syn_bit sg) (TcpLayerOldSyn.textSeg_no_fin_bit hseg hfin)
      (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns')
      (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
      (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot)
      (TcpLayerOldSyn.textSeg_bytes hbytes) noKept5
  rw [hc6] at hrun6
  obtain rfl := TcpLayerArrive.ok_inj hrun6
  rw [keptPeerFin_none_iff]
  rintro ⟨-, lo, hi⟩
  rw [hc'] at lo hi
  exact hnk6 ⟨lo, hi⟩

/-- **The FIN arm of `synRecv_go_recv_fields`**: the same conclusion for a segment carrying <FIN>;
the text and FIN stage is `TcpLayerTopDataGeneralGoTextFin.text_fin_accept` (or `text_fin_zero` for
the zero-window allowance). -/
theorem synRecv_go_recv_fields_fin {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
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
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro inc'
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨h2, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, -, -⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, p, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin,
    hcms5, run6, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail_fin
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst past hack
      hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv h2cms
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨-, hcold5, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have hu5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by rw [hcold5, h2cold]
  have hcons5 : c5.recv_cold.consumed = c.recv_cold.consumed := by rw [hcold5, h2cold]
  have hcg := TcpLayerTopDataGeneralGo.rx_clauses_congr (bufLaw laws) (runsLaw laws) h5recv hu5
    hcons5 h5fin h5buf h5early inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt (runsLaw laws) c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt (bufLaw laws) c5 inc.agreed inc.proto
      (receivedStream (entries inc.log)).length := hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt (bufLaw laws) (runsLaw laws) c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, h5fin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
      (keptPeerFin c6).toList := by
    rw [hq, hc']; rfl
  have hstate5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact h2
  have oldRx : TcpLayerOldSyn.OldRx inc.agreed inc.proto x := by
    obtain ⟨rs, received, -⟩ := hrcv5
    exact .of_past (by rw [hxseg]; exact past) (by rw [hxseg]; exact hseg) hnxt
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (by rw [received]; rfl)
  have segText : SegRel (TcpLayerOldSyn.textSeg sg) (TcpLayerOldSyn.textRx x).seg :=
    TcpLayerOldSyn.textSeg_rel (by rw [hxseg]; exact hseg)
  have noSyn : (TcpLayerOldSyn.textRx x).seg.header.flags.syn = false :=
    TcpLayerOldSyn.textSegment_syn x.seg
  have finText : (TcpLayerOldSyn.textRx x).seg.header.flags.fin = seg.header.flags.fin := by
    rw [TcpLayerOldSyn.textRx_seg, TcpLayerOldSyn.textSegment_fin, hxseg]
  have dataText : ∀ i, i < (TcpLayerOldSyn.textSeg sg).text.val →
      (TcpLayerOldSyn.textRx x).seg.data.getD i 0 =
        UInt8.ofNat (bytes.val.getD ((TcpLayerOldSyn.textSeg sg).at.val + i) 0#u8).val := by
    rw [TcpLayerOldSyn.textSeg_at, TcpLayerOldSyn.textSeg_text, TcpLayerOldSyn.textRx_seg,
      TcpLayerOldSyn.textSegment_data, hxseg]
    exact hdata
  have bytesText := TcpLayerOldSyn.textSeg_bytes hbytes
  have estText : established inc.agreed
      (inc.proto ++ [.received (TcpLayerOldSyn.textRx x)]) = true :=
    (TcpLayerOldSyn.established_text oldRx.peerSyn).trans hest1
  -- The text and FIN stage: an acceptable segment's (`text_fin_accept`); one the zero-window
  -- allowance lets through (`text_fin_zero_queue`, `text_fin_zero`).
  obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
      RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
      RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) := by
    apply TcpLayerOldSyn.receive_after_text oldRx
    rcases hverd with h0 | ⟨h0, hw0, -⟩
    · exact TcpLayerTopDataGeneralGoTextFin.text_fin_accept (bufLaw laws) (runsLaw laws)
        (c := c5) (x := TcpLayerOldSyn.textRx x) hstate5 (by rw [h5recv]; exact hrfin) segText
        bytesText dataText noSyn (finText.trans hfin)
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
        (Bool.or_eq_true_iff.mpr (Or.inl estText)) hcms5
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hlo)
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
        (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 hearly5 noKept5 run6
    · have hz : c5.recv.edge.val = c5.recv.next.val := by
        rw [h5recv]; unfold rxRcvWnd at hw0; omega
      have hnacc : x.d.verdict ≠ .accept := by rw [hacc, h0]; intro h; cases h
      have hrq := TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (x := TcpLayerOldSyn.textRx x) hstate5 (by rw [h5recv]; exact hrfin) segText
        bytesText noSyn (finText.trans hfin) hnacc hq6 hz hcms5
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
        (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot) hrcv5 noKept5 run6
      exact ⟨hrq, TcpLayerTopDataGeneralGoTextFin.text_fin_zero (bufLaw laws) (runsLaw laws)
        (c := c5) (x := TcpLayerOldSyn.textRx x) hstate5 (by rw [h5recv]; exact hrfin) segText
        bytesText noSyn (finText.trans hfin) hnacc
        (by rw [h5recv]; exact hnxt) hq6 (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
        hz hcms5 (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
        (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 noKept5 run6⟩
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    show receivedStream (entries (procInc inc (Entry.received x m :: es)).log) = _
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  refine ⟨hrq, ?_, ?_, ?_⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hc']
    unfold RcvSyncAt at hrcv6 ⊢
    rw [hproto, hagreed, o_rs, o_pfin, o_sa]
    exact hrcv6
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
    intro _ _
    rw [hc']
    unfold RecvBufAt at hbuf6 ⊢
    rw [hproto, hagreed, hdelivered, o_rd, o_po, o_ab]
    exact hbuf6
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hc']
    unfold RecvEarlyAt at hearly6 ⊢
    rw [hproto, hagreed, o_ro, o_ab]
    exact hearly6

/-- **The receive-side fields of the processed SYN-RECEIVED row**: the text
stage runs on the row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 with the old
row's receiving side (RFC 9293 section 3.10.7.4, seventh check: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers"), so `TcpLayerTopDataGeneralGoTextOpen.text_open_accept` gives the
log's receive state, octets and early runs after the arrival; the reaction
entries leave them (`receive_obs_cwnd`). Also the decision's queue
(`ReceiveQueueOk`). `hest1` is `synRecv_go_established`. -/
theorem synRecv_go_recv_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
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
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_recv_fields_fin state wf hm hph hlo hwnd hruns hroom hnot hseg hrst past hack
      hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt hrwnd hq hes hest1
  · intro inc'
    have hst : c.state = .SynReceived := state
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
    obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
        hrst past hack hverd hrfin hnoKept hbytes hgo hrun
    have hst' := hstFin hfin
    have h3 := h3Fin hfin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
    have wf0 := wf
    have recvRing := wf0.recv_ring
    have hConnected := wf0.connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rw [← hst']; exact h3
    obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin,
      hc6, post, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
    have hc' : c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } :=
      TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
    obtain ⟨-, hcold5, -⟩ :=
      TcpLayerOldSyn.entered_shape (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
    have hu5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by rw [hcold5, h2cold]
    have hcons5 : c5.recv_cold.consumed = c.recv_cold.consumed := by rw [hcold5, h2cold]
    have hcg := TcpLayerTopDataGeneralGo.rx_clauses_congr (bufLaw laws) (runsLaw laws) h5recv hu5
      hcons5 h5fin h5buf h5early inc.agreed inc.proto (receivedStream (entries inc.log)).length
    have hrcv5 : RcvSyncAt (runsLaw laws) c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
    have hbuf5 : RecvBufAt (bufLaw laws) c5 inc.agreed inc.proto
        (receivedStream (entries inc.log)).length := hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
    have hearly5 : RecvEarlyAt (bufLaw laws) (runsLaw laws) c5 inc.agreed inc.proto :=
      hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
    have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, h5fin]
      exact hnoKept
    have hmin : min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
    have hkn := synRecv_go_kept_none state wf hlo hwnd hruns hroom hnot hseg hrst past hack hfin
      hverd hrfin hnoKept hbytes hgo hrun
    rw [hmin] at hruns
    have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) := by
      rw [hq, hkn, Option.toList_none, List.append_nil, hc']
    have oldRx : TcpLayerOldSyn.OldRx inc.agreed inc.proto x := by
      obtain ⟨rs, received, -⟩ := hrcv5
      exact .of_past (by rw [hxseg]; exact past) (by rw [hxseg]; exact hseg) hnxt
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (by rw [received]; rfl)
    have segText : SegRel (TcpLayerOldSyn.textSeg sg) (TcpLayerOldSyn.textRx x).seg :=
      TcpLayerOldSyn.textSeg_rel (by rw [hxseg]; exact hseg)
    have noSyn : (TcpLayerOldSyn.textRx x).seg.header.flags.syn = false :=
      TcpLayerOldSyn.textSegment_syn x.seg
    have finText : (TcpLayerOldSyn.textRx x).seg.header.flags.fin = seg.header.flags.fin := by
      rw [TcpLayerOldSyn.textRx_seg, TcpLayerOldSyn.textSegment_fin, hxseg]
    have dataText : ∀ i, i < (TcpLayerOldSyn.textSeg sg).text.val →
        (TcpLayerOldSyn.textRx x).seg.data.getD i 0 =
          UInt8.ofNat (bytes.val.getD ((TcpLayerOldSyn.textSeg sg).at.val + i) 0#u8).val := by
      rw [TcpLayerOldSyn.textSeg_at, TcpLayerOldSyn.textSeg_text, TcpLayerOldSyn.textRx_seg,
        TcpLayerOldSyn.textSegment_data, hxseg]
      exact hdata
    have bytesText := TcpLayerOldSyn.textSeg_bytes hbytes
    have estText : established inc.agreed
        (inc.proto ++ [.received (TcpLayerOldSyn.textRx x)]) = true :=
      (TcpLayerOldSyn.established_text oldRx.peerSyn).trans hest1
    -- The text stage: an acceptable segment's text is taken (`text_open_accept`); one the
    -- zero-window allowance lets through is not (`text_open_zero_window`).
    obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
        RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) := by
      apply TcpLayerOldSyn.receive_after_text oldRx
      rcases hverd with h0 | ⟨h0, hw0, -⟩
      · obtain ⟨hrq, hrcv6, hbuf6, hearly6, -⟩ :=
          TcpLayerTopDataGeneralGoTextOpen.text_open_accept (bufLaw laws) (runsLaw laws) (c := c5)
            (x := TcpLayerOldSyn.textRx x) (sg := TcpLayerOldSyn.textSeg sg)
            (sl := TcpLayerOldSyn.textSeg sg) (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
            segText rfl rfl
            (TcpLayerOldSyn.textSeg_no_syn_bit sg) (TcpLayerOldSyn.textSeg_no_fin_bit hseg hfin)
            bytesText dataText noSyn (Or.inl (finText.trans hfin))
            (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
            (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (Bool.or_eq_true_iff.mpr (Or.inl estText))
            (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
            (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hlo)
            (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
            (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 hearly5 noKept5 hc6
        exact ⟨hrq, hrcv6, hbuf6, hearly6⟩
      · have hz : c5.recv.edge.val = c5.recv.next.val := by
          rw [h5recv]; unfold rxRcvWnd at hw0; omega
        exact TcpLayerTopDataGeneralGoTextZero.text_open_zero_window (bufLaw laws) (runsLaw laws)
          (x := TcpLayerOldSyn.textRx x) post (by rw [h5recv]; exact hrfin)
          (by change x.d.verdict ≠ _; rw [hacc, h0]; intro h; cases h)
          (by rw [h5recv]; exact hnxt) hq6
          (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
          (by rw [h5early, h5recv]; exact hruns) hz hrcv5 hbuf5
    have hws := cwndOnly_proj hes
    have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
    have hagreed : inc'.agreed = inc.agreed := rfl
    have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
      show receivedStream (entries (procInc inc (Entry.received x m :: es)).log) = _
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
      exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
        (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
    obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
      TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) hws
    refine ⟨hrq, ?_, ?_, ?_⟩
    · change HasFourTuple c'.state → c'.state ≠ .SynSent →
        RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
      intro _ _
      rw [hc']
      unfold RcvSyncAt at hrcv6 ⊢
      rw [hproto, hagreed, o_rs, o_pfin, o_sa]
      exact hrcv6
    · change HasFourTuple c'.state → c'.state ≠ .SynSent →
        RecvBufAt (bufLaw laws) c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
      intro _ _
      rw [hc']
      unfold RecvBufAt at hbuf6 ⊢
      rw [hproto, hagreed, hdelivered, o_rd, o_po, o_ab]
      exact hbuf6
    · change HasFourTuple c'.state → c'.state ≠ .SynSent →
        RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
      intro _ _
      rw [hc']
      unfold RecvEarlyAt at hearly6 ⊢
      rw [hproto, hagreed, o_ro, o_ab]
      exact hearly6

#print axioms synRecv_go_recv_fields

/-- The receive tail keeps every run above RCV.NXT. A FIN taken in order
clears the runs, and a FIN kept for later is backed by a run ending at it. -/
theorem synRecv_go_early_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm' : Nat} {l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc' : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hefe : c.recv_cold.early_fin = seq.FAR ∨ c.recv_cold.early_fin.val < c.recv.edge.val)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_fin_below_edge.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hst : c.state = .SynReceived := state
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨h2, cms2⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  cases hfin : seg.header.flags.fin
  · obtain ⟨-, c3, c4, p, c5, c6, -, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, hc6, post,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
    have hc' : c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } :=
      TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
    have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, h5fin]
      exact hnoKept
    have hmin : min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
    have hruns' := hruns
    rw [hmin] at hruns'
    obtain ⟨c6', hrun6, -, hnk6, mark6⟩ :=
      TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame (bufLaw laws) (runsLaw laws)
        c5 (TcpLayerOldSyn.textSeg sg) bytes (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
        (TcpLayerOldSyn.textSeg_no_syn_bit sg) (TcpLayerOldSyn.textSeg_no_fin_bit hseg hfin)
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns')
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
        (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot)
      (TcpLayerOldSyn.textSeg_bytes hbytes) noKept5
    rw [hc6] at hrun6
    obtain rfl := TcpLayerArrive.ok_inj hrun6
    have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
        ((bufLaw laws).view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
      rw [h5recv, h5buf]; exact hroom
    obtain ⟨-, -, -, b_runs, -, -, b_edge6, -, -, -, -, -, b_next_clear, -, -⟩ :=
      TcpLayerTopDataGeneralGoTextBounds.text_open_bounds (bufLaw laws) (runsLaw laws) post hroom5
    have post6 := post
    dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at post6
    obtain ⟨heq6, -⟩ := post6
    have hs6 : c6.state ≠ .SynSent := by
      intro hh
      have e : c6.state = c5.state := by rw [heq6]
      rw [e, h5st] at hh
      rcases h2 with h | h | h <;> rw [h] at hh <;> cases hh
    refine ⟨?_, ?_, ?_⟩
    · change HasFourTuple c'.state → ∀ r ∈ boardOf ((runsLaw laws).view c'.early.rows) c'.early.len,
        c'.recv.next.val < r.1
      intro _
      rw [hc']
      exact TcpLayerTopDataEarlyAbove.above_of_runs b_runs b_next_clear
    · change HasFourTuple c'.state → (keptPeerFin c').isSome = true → _
      intro _ hsome
      have hnone : keptPeerFin c' = none := by
        rw [keptPeerFin_none_iff]
        rintro ⟨-, lo, hi⟩
        rw [hc'] at lo hi
        exact hnk6 ⟨lo, hi⟩
      rw [hnone] at hsome
      cases hsome
    · intro _ _
      rw [hc']
      change c6.recv_cold.early_fin = seq.FAR ∨
        (c6.state ≠ .SynSent ∧ c6.recv_cold.early_fin.val < c6.recv.edge.val)
      rcases mark6 with m | m
      · rw [m, h5fin]
        rcases hefe with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hs6, by rw [b_edge6, h5recv]; exact h⟩
      · exact Or.inl m
  · obtain ⟨-, _, _, _, c5, c0, c6, -, -, -, -, -, -, h5st, h5recv, h5buf, -, h5fin, -, -, _,
      post, ⟨unheld, mark0⟩, tail, final⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail_fin
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst past hack
        hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv cms2
    have hc' : c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } :=
      TcpLayerTopHandshakeSynRecvGoTail.final_row final
    have room5 : c5.recv.edge.val - c5.recv.next.val ≤
        ((bufLaw laws).view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
      rw [h5buf, h5recv]
      exact hroom
    obtain ⟨-, -, -, runs, -, -, b_edge0, -, -, -, -, -, nextClear, -, -⟩ :=
      TcpLayerTopDataGeneralGoTextBounds.text_open_bounds (bufLaw laws) (runsLaw laws) post room5
    have post0 := post
    dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at post0
    obtain ⟨heq0, -⟩ := post0
    have hs0 : c0.state ≠ .SynSent := by
      intro hh
      have e : c0.state = c5.state := by rw [heq0]
      rw [e, h5st] at hh
      rcases h2 with h | h | h <;> rw [h] at hh <;> cases hh
    have field0 : c0.recv_cold.early_fin = seq.FAR ∨
        (c0.state ≠ .SynSent ∧ c0.recv_cold.early_fin.val < c5.recv.edge.val) := by
      rcases mark0 with m | m
      · rw [m, h5fin]
        rcases hefe with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hs0, by rw [h5recv]; exact h⟩
      · exact Or.inl m
    have efield : c6.recv.fin = false → c6.recv_cold.early_fin = seq.FAR ∨
        (c6.state ≠ .SynSent ∧ c6.recv_cold.early_fin.val < c6.recv.edge.val) := by
      intro hrf6
      rcases tail with ⟨_, _, _, _, _, _, _, took, _, _⟩ | ⟨_, _, shape⟩ | ⟨_, _, held⟩
      · rw [took] at hrf6; cases hrf6
      · rw [shape]
        change c0.recv_cold.early_fin = seq.FAR ∨
          (c0.state ≠ .SynSent ∧ c0.recv_cold.early_fin.val < c0.recv.edge.val)
        rw [b_edge0]; exact field0
      · obtain ⟨ao, -, hb⟩ := held
        rcases hb with ⟨same, _⟩ | ⟨_, below, _idx, _run, _, _, _, _, cut | drop⟩
        · rw [same]
          change c0.recv_cold.early_fin = seq.FAR ∨
            (c0.state ≠ .SynSent ∧ c0.recv_cold.early_fin.val < c0.recv.edge.val)
          rw [b_edge0]; exact field0
        · obtain ⟨-, fin, tbl, n, finv, -, -, ceq⟩ := cut
          rw [ceq]
          refine Or.inr ⟨hs0, ?_⟩
          change fin.val < c0.recv.edge.val
          rw [finv, b_edge0]; exact below
        · obtain ⟨-, mask, -, ceq⟩ := drop
          rw [ceq]
          exact Or.inl rfl
    have lower := TcpLayerTopDataEarlyAbove.above_of_runs runs nextClear
    have fields : (∀ r ∈ boardOf ((runsLaw laws).view c6.early.rows) c6.early.len,
        c6.recv.next.val < r.1) ∧
        ((keptPeerFin c6).isSome = true →
          ∃ r ∈ boardOf ((runsLaw laws).view c6.early.rows) c6.early.len,
            r.2 = c6.recv_cold.early_fin.val) := by
      rcases tail with ⟨_, _, _, _, _, _, _, took, empty, _⟩ | ⟨_, _, shape⟩ | ⟨_, _, held⟩
      · refine ⟨?_, ?_⟩
        · intro r hr
          rw [empty, TcpLayerTopDataRunsMem.boardOf_zero] at hr
          exact False.elim (List.not_mem_nil hr)
        · have none := (keptPeerFin_none_iff c6).2 (fun ⟨h, _, _⟩ => by rw [took] at h; cases h)
          rw [none]
          intro h
          cases h
      · rw [shape]
        refine ⟨lower, ?_⟩
        have none := (keptPeerFin_none_iff c0).2 (fun ⟨_, lo, hi⟩ => unheld ⟨lo, hi⟩)
        change (keptPeerFin c0).isSome = true → _
        rw [none]
        intro h
        cases h
      · exact TcpLayerTopCloseArriveFinTake.finHeldBoard_early_fields
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (runsLaw laws) held runs.len_le lower unheld
    refine ⟨?_, ?_, ?_⟩
    · intro _
      rw [hc']
      exact fields.1
    · intro _ active
      rw [hc'] at active ⊢
      exact fields.2 active
    · intro _ hrf
      rw [hc'] at hrf ⊢
      exact efield hrf

#print axioms synRecv_go_early_fields

end Recv

end TcpLayerTopHandshakeSynRecvGoMatch
