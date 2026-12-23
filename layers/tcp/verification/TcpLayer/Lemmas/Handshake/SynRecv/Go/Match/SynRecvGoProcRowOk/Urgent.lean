import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.TsAndAck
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



open TcpLayerTopDataGeneralGoTextSpec (RxUrgentAt) in
/-- **The FIN arm of `synRecv_go_urgent_fields`**: the same conclusion for a segment carrying
<FIN>. Both fields are read only while the peer's FIN is not taken (`c'.recv.fin = false`), so the
arm that takes the FIN (`open_tail_shape_fin`, A) holds vacuously. In the other two the final row
has the receive side, the urgent signal and the reports of `c0`, the row the text stage of the
segment without its FIN leaves (B: only an ACK owed; C: `FinHeldBoard` changes the held runs, the
held FIN and the cold mask), so `TcpLayerTopDataGeneralGo.go_text_urgent_open` on that FIN-free
stage gives RCV.UP and the urgent signal: `note_urgent` reads the same sequence number, urgent
pointer and URG bit on both segments. -/
theorem synRecv_go_urgent_fields_fin {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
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
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.rx_urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.rx_urgent_floor.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨h2, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, -, -⟩ := synRecv_go_ack_send state wf hgo
  have h2rep := (synRecv_go_ack_timer state wf hfin0 hgo).2
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, p, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, -, -,
    -, -, -, post0, -, hcase, hfinal⟩ :=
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
  -- The FIN step: (A) takes the FIN; (B, C) keep `c0`'s receive side, urgent signal and reports.
  have hstep : c6.recv.fin = true ∨
      (c6.recv = c0.recv ∧ c6.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled ∧
        c6.reports = c0.reports) := by
    rcases hcase with ⟨_, _, _, _, _, _, _, hf6, -⟩ | ⟨-, -, hc6⟩ | ⟨-, -, held⟩
    · exact Or.inl hf6
    · rw [hc6]; exact Or.inr ⟨rfl, rfl, rfl⟩
    · unfold TcpLayerTopCloseArriveFinTake.FinHeldBoard at held
      obtain ⟨_, -, ⟨hc6, -⟩ | ⟨-, -, _, _, -, -, -, -,
        ⟨-, _, _, _, -, -, -, hc6⟩ | ⟨-, _, -, hc6⟩⟩⟩ := held
      all_goals (rw [hc6]; exact Or.inr ⟨rfl, rfl, rfl⟩)
  have htail : c'.recv.fin = true ∨
      (c'.recv = c0.recv ∧ c'.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled ∧
        c'.reports = c0.reports) := by
    rw [hc']; exact hstep
  obtain ⟨hc5s, hcold5, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    rw [hcold5, h2cold]
  have hrep5 : c5.reports = c.reports := by
    rw [← h2rep, hc5s]
  have h5open : c5.state ≠ .Closed := by
    rw [h5st]; rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hdelivered : receivedStream (entries (procInc inc (Entry.received x m :: es)).log) =
      receivedStream (entries inc.log) := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
  obtain ⟨-, -, -, -, -, -, o_up, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have oldRx : TcpLayerOldSyn.OldRx inc.agreed inc.proto x := by
    obtain ⟨rs, received, -⟩ := hm.rcv_sync hft hnss
    exact .of_past (by rw [hxseg]; exact past) (by rw [hxseg]; exact hseg) hnxt
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (by rw [received]; rfl)
  have segText : SegRel (TcpLayerOldSyn.textSeg sg) (TcpLayerOldSyn.textRx x).seg :=
    TcpLayerOldSyn.textSeg_rel (by rw [hxseg]; exact hseg)
  have estText := (TcpLayerOldSyn.established_text oldRx.peerSyn).trans hest1
  -- `note_urgent` reads the URG bit alike on the segment and on the segment without its FIN.
  have hslu : (((TcpLayerOldSyn.textSeg sg).flags &&& arrive.URG) != 0#u8) =
      (((TcpLayerTopCloseArriveFinTake.finFree (TcpLayerOldSyn.textSeg sg)).flags &&&
        arrive.URG) != 0#u8) := by
    rw [TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag
        (TcpLayerArrive.has_urg (TcpLayerOldSyn.textSeg sg).flags),
      TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag
        (TcpLayerArrive.has_urg
          (TcpLayerTopCloseArriveFinTake.finFree (TcpLayerOldSyn.textSeg sg)).flags),
      TcpLayerTopCloseArriveFinTake.finFree_urg]
  -- The urgent facts of the FIN-free text stage, carried to `c'` when the FIN is not taken.
  have hurgAll : c'.recv.fin = false →
      RxUrgentAt c' inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) := by
    intro hcf
    have htl : c'.recv = c0.recv ∧ c'.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled ∧
        c'.reports = c0.reports := by
      rcases htail with h | h
      · rw [h] at hcf; cases hcf
      · exact h
    obtain ⟨-, -, -, -, urgText⟩ :=
      TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c')
        (x := TcpLayerOldSyn.textRx x) (sl := TcpLayerOldSyn.textSeg sg)
        hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open
        (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0)
        segText rfl hslu segText.urgent hact (phase_synchronized_of_established estText)
        hnxt (fun _ => htl)
    exact TcpLayerOldSyn.urgent_text oldRx hph hest1 urgText
  refine ⟨?_, ?_⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.recv.fin = false →
      RxUrgentAt c' (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto
        (receivedStream (entries (procInc inc (Entry.received x m :: es)).log)).length
    intro _ _ hcf
    have hurg := (hurgAll hcf).1
    rw [hproto, hagreed, hdelivered]
    unfold RxUrgentAt at hurg ⊢
    rw [o_up]
    exact hurg
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.recv.fin = false →
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset (procInc inc (Entry.received x m :: es)).agreed
            (procInc inc (Entry.received x m :: es)).proto = some v →
          v ≤ (receivedStream (entries (procInc inc (Entry.received x m :: es)).log)).length)
    intro _ _ hcf
    obtain ⟨-, hfloor1, hfloor2⟩ := hurgAll hcf
    rw [hproto, hagreed, hdelivered, o_up]
    exact ⟨hfloor1, hfloor2⟩

open TcpLayerTopDataGeneralGoTextSpec (RxUrgentAt) in
/-- **`rx_urgent_sync` and `rx_urgent_floor` of the processed SYN-RECEIVED
row**: the steps before the text stage keep the receiving side, the urgent
signal, the reports and the receive buffer (`synRecv_go_ack_send`,
`synRecv_go_ack_timer`, `TcpLayerTopCloseArriveClosingGoTail.pre_text_shape`),
so `TcpLayerTopDataGeneralGo.go_text_urgent_open` gives RCV.UP and the urgent
signal against the log after the arrival; the reaction entries leave the
delivered stream and the urgent offset (`receive_obs_cwnd`). `hest1` is `synRecv_go_established`. -/
theorem synRecv_go_urgent_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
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
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.rx_urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.rx_urgent_floor.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_urgent_fields_fin state wf hm hph hfin0 hlo hwnd hruns hroom hnot hseg hrst
      past hack hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hact hnxt hes hest1
  · have hst : c.state = .SynReceived := state
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
    obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
        hrst past hack hverd hrfin hnoKept hbytes hgo hrun
    have hst' := hstFin hfin
    have h3 := h3Fin hfin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, h2recv, -⟩ :=
      synRecv_go_ack_send state wf hgo
    have h2rep := (synRecv_go_ack_timer state wf hfin0 hgo).2
    have wf0 := wf
    have recvRing := wf0.recv_ring
    have hConnected := wf0.connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rw [← hst']; exact h3
    obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, -, -, -, post,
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
    obtain ⟨hc5s, hcold5, -⟩ :=
      TcpLayerOldSyn.entered_shape (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
    have hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
      rw [hcold5, h2cold]
    have hrep5 : c5.reports = c.reports := by
      rw [← h2rep, hc5s]
    have h5open : c5.state ≠ .Closed := by
      rw [h5st]; rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have oldRx : TcpLayerOldSyn.OldRx inc.agreed inc.proto x := by
      obtain ⟨rs, received, -⟩ := hm.rcv_sync hft hnss
      exact .of_past (by rw [hxseg]; exact past) (by rw [hxseg]; exact hseg) hnxt
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (by rw [received]; rfl)
    have segText : SegRel (TcpLayerOldSyn.textSeg sg) (TcpLayerOldSyn.textRx x).seg :=
      TcpLayerOldSyn.textSeg_rel (by rw [hxseg]; exact hseg)
    have estText := (TcpLayerOldSyn.established_text oldRx.peerSyn).trans hest1
    obtain ⟨-, -, -, -, urgText⟩ :=
      TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c')
        (x := TcpLayerOldSyn.textRx x) (sl := TcpLayerOldSyn.textSeg sg)
        hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open
        (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post)
        segText rfl rfl segText.urgent hact (phase_synchronized_of_established estText)
        hnxt (fun _ => by rw [hc']; exact ⟨rfl, rfl, rfl⟩)
    obtain ⟨hurg, hfloor1, hfloor2⟩ := TcpLayerOldSyn.urgent_text oldRx hph hest1 urgText
    have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    have hproto : (procInc inc (Entry.received x m :: es)).proto =
        inc.proto ++ [.received x] ++ proj es :=
      TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
    have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    have hdelivered : receivedStream (entries (procInc inc (Entry.received x m :: es)).log) =
        receivedStream (entries inc.log) := by
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
      exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
        (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he))
    obtain ⟨-, -, -, -, -, -, o_up, -⟩ :=
      TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) hws
    refine ⟨?_, ?_⟩
    · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.recv.fin = false →
        RxUrgentAt c' (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto
          (receivedStream (entries (procInc inc (Entry.received x m :: es)).log)).length
      intro _ _ _
      rw [hproto, hagreed, hdelivered]
      unfold RxUrgentAt at hurg ⊢
      rw [o_up]
      exact hurg
    · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.recv.fin = false →
        c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
        (c'.recv_cold.urgent_signaled = false →
          ∀ v, rcvUpOffset (procInc inc (Entry.received x m :: es)).agreed
              (procInc inc (Entry.received x m :: es)).proto = some v →
            v ≤ (receivedStream (entries (procInc inc (Entry.received x m :: es)).log)).length)
      intro _ _ _
      rw [hproto, hagreed, hdelivered, o_up]
      exact ⟨hfloor1, hfloor2⟩

#print axioms synRecv_go_urgent_fields

/-- The ACK stage of a SYN-RECEIVED row and the send-side urgent pointer:
`accept_ack` on `synAckedRow` keeps SND.UP (`accept_ack_sync_retransmit_spec`)
and clears the urgent flag exactly when the lifted SEG.ACK reaches it
(`accept_ack_stage_detail_spec`, `AdvanceUnaTimers`); without a sent FIN
(`hfin0`) the stage's row is its result. -/
theorem synRecv_go_ack_urgent {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (ack0 : U64) (hlift0 : seq.lift_seq c.send.una sg.ack = ok ack0) :
    c2.send_cold.urgent = c.send_cold.urgent ∧
      c2.send_cold.urgent_active =
        (if c.send_cold.urgent_active && (ack0 >= c.send_cold.urgent) then false
         else c.send_cold.urgent_active) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, hlift, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  obtain rfl : ack = ack0 := TcpLayerArrive.ok_inj (hlift.symm.trans hlift0)
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
    ackInside.window_low
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  rw [hacc] at hgo
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have state6 : opened.state = .Established ∨ opened.state = .FinWait1 ∨ opened.state = .FinWait2 ∨
      opened.state = .CloseWait ∨ opened.state = .Closing ∨ opened.state = .LastAck := by
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have inRangeFacts := core
  have hurg := inRangeFacts.urgent_send_kept
  obtain ⟨step3, c3', r, hrun3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r_timers, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  have hnf : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) = false := by
    change (match c.incarnation.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) = false
    rcases hfin0 with h0 | h0
    · have h0' : c.incarnation.send.fin = .None := h0
      rw [h0']
    · have h0' : c.incarnation.send.fin = .Queued := h0
      rw [h0']
  have hr : c2 = r := (r_after.1 hnf).2
  refine ⟨by rw [sameNext]; exact hurg, ?_⟩
  rw [hr]
  exact (r_timers advancing).1.2.2.2.2.2

#print axioms synRecv_go_ack_urgent

/-- The send-side urgent pointer of the processed SYN-RECEIVED row: the
ACK stage's (`synRecv_go_ack_urgent`), the receive tail keeping the send-side
cold fields, with or without <FIN> (`open_tail_frame`, `tailKeep_of_tailFrame`). -/
theorem synRecv_go_cold_urgent {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active =
        (if c.send_cold.urgent_active && (c'.send.una >= c.send_cold.urgent) then false
         else c.send_cold.urgent_active) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, hsend, -, -, -, -, -, -, -, -, ⟨h2, cms2⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, hlift, -, -, -, -, -, h2una, -, -, -, -, -, -, h2recv, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>, changes only `TailFrame`'s fields
  -- (`open_tail_frame`), which keep the send-side cold state.
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, -, -, -, -, -, frame, -, -, -, -, -,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail_frame
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun h2 h2recv (fun _ => cms2)
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨hc5s, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have hcold : c'.send_cold = c2.send_cold := by
    rw [hc']
    exact (TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame).cold.trans (by rw [hc5s])
  have huna : c'.send.una = ack := by rw [hsend]; exact h2una
  obtain ⟨hu, ha⟩ := synRecv_go_ack_urgent state wf hfin0 hgo ack hlift
  rw [hcold, huna]
  exact ⟨hu, ha⟩
#print axioms synRecv_go_cold_urgent

/-- **`urgent_sync` of the processed SYN-RECEIVED row** against the record's
new last log. Before the ACK no stream octet is acknowledged (SND.UNA = ISS,
`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin` on the endpoint trace
`htr`); the ACK acknowledges our SYN and SEG.ACK - ISS - 1 octets
(`ackedStreamOffset_snoc_received`, the processed row's `snd_sync`); the native
row keeps SND.UP and clears the urgent flag exactly when SEG.ACK reaches it
(`hurg`, `huact`: `synRecv_go_cold_urgent`); the reaction entries are no
`SEND` calls and only `cwndReduced` protocol events. -/
theorem synRecv_go_urgent_sync
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hui : c.send.una = c.send.iss)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)))
    (hurg : c'.send_cold.urgent = c.send_cold.urgent)
    (huact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (c'.send.una >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hiu : c.send.iss.val = c.send.una.val := (congrArg UScalar.val hui).symm
  have hki := congrArg UScalar.val k.iss
  have hkm := congrArg UScalar.val k.max
  have hadv : c.send.una.val < c'.send.una.val := k.una_gt
  have hle : c'.send.una.val ≤ c.send.max.val := by have := k.una_le; omega
  have hmax_buf' : c.send.max.val ≤ textStart c + c.send_buffer.len.val := by
    rcases hfin0 with hf | hf <;> rw [hf] at hsmb <;> simpa using hsmb
  have hold_off := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE
    htr hm hft hfin0 (by omega) (by omega) hdiff hmax_buf'
  have hts : textStart c = c.send.iss.val + 1 := by unfold textStart; omega
  rw [hts, Nat.sub_self] at hold_off
  have hss := hm.snd_sync hft (by omega)
  have hgap : c'.send.una.val - c.send.una.val < 2147483648 := by omega
  obtain ⟨hlt32, hdelta⟩ := TcpLayerTopDataGeneralGoAdvRow.ofNat32_lt_sub
    (u := c.send.una.val) (v := c'.send.una.val) hadv hgap
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hs' := hsnd' hft' (by omega)
  have hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have h := hs'.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h
  have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h := hs'.2.2.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h.trans (decide_eq_true (by omega))
  have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hss.2.2.2.1]; exact decide_eq_false (by omega)
  have hcw : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
      ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
      (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced
        inc.agreed p t) _ _ hws
  have hrx := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed
    inc.proto x
  simp only [hss.1, hss.2.1, hnew, hsa0, hsa', Option.isSome_some, hlt32, Bool.not_false,
    Bool.and_self, ↓reduceIte, hdelta, hold_off, Nat.zero_add] at hrx
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
  have hnew_off : ackedStreamOffset (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = c'.send.una.val - c.send.iss.val - 1 := by
    rw [hproto]
    change ackedStreamOffset inc.agreed _ = _
    rw [hcw, hrx]
    omega
  have hurgE : urgentEndOffset (entries (procInc inc (Entry.received x m :: es)).log) =
      urgentEndOffset (entries inc.log) := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    rw [show entries inc.log ++ Entry.received x m :: es = entries inc.log ++ [Entry.received x m] ++ es
      by simp]
    rw [TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
      TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
  have hold := hm.urgent_sync hft
  dsimp only [Fld.holds]
  intro _
  rw [hurgE, hurg, huact, hnew_off, k.iss]
  revert hold
  cases urgentEndOffset (entries inc.log) with
  | none =>
    intro hold
    simp only at hold ⊢
    simp [hold]
  | some off =>
    intro hold
    simp only at hold ⊢
    obtain ⟨hu, hiff⟩ := hold
    rw [hold_off] at hiff
    by_cases hge : c'.send.una >= c.send_cold.urgent
    · have hgev : c.send_cold.urgent.val ≤ c'.send.una.val := hge
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        simp only [Bool.true_and, hge, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff,
          Nat.not_lt]
        exact ⟨False.elim, by omega⟩
    · have hltv : c'.send.una.val < c.send_cold.urgent.val := by
        have : ¬ (c.send_cold.urgent.val ≤ c'.send.una.val) := hge
        omega
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        rw [hua] at hiff
        simp only [Bool.true_and, hge, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
          at hiff ⊢
        exact ⟨fun _ => hu', by omega⟩

#print axioms synRecv_go_urgent_sync

open TcpLayerTopDataGeneralGoAckBuf (finAt) in
/-- **The send buffer of the processed SYN-RECEIVED row** when the ACK covers no
text (SEG.ACK <= the text start: only our SYN): the ACK stage drops nothing
(`synRecv_go_ack_send`) and the receive tail keeps the send side. -/
theorem synRecv_go_send_len {M Rw Ow : Type}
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
    (hcover : c'.send.una.val ≤ textStart c) :
    c'.send_buffer.len.val = c.send_buffer.len.val := by
  obtain ⟨-, hsend, -, -, -, -, -, -, -, -, -, -, -, -, -, hbuf⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, -, -, -, -, -, -, h2una, -, -, -, -, -, -, -, h2len, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have hack_eq : c'.send.una = ack := by rw [hsend]; exact h2una
  have hts : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have hav := congrArg UScalar.val hack_eq
  rw [hbuf, h2len]
  rw [← hts]
  omega

#print axioms synRecv_go_send_len

end Recv

end TcpLayerTopHandshakeSynRecvGoMatch
