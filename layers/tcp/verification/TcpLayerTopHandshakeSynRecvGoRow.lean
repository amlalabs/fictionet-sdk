import TcpLayerTopHandshakeSynRecvGoTail

/-! # Row clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoRow`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing";
section 3.10.4: a CLOSE in SYN-RECEIVED queued a FIN, and the row enters
FIN-WAIT-1 instead. The native run: `arrive_ack_with` on the SYN-RECEIVED row
is `accept_ack` on the row `synAckedRow` makes
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`), and the
receive tail runs on its result (`TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape`).

`synRecv_go_row_clauses`: the processed row `c'` is ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 with SND.UNA = SEG.ACK past ISS, and meets these clauses of
`ProcRowOk`, each stated as `ProcRowOk` states it, from the old row's
clauses (`RowsInv` and `NotBeforeInv` at the slot, read on the row with its
clock step) and the fields the ACK check and the tail keep: `live_no_reset`,
`live_no_close_report`, `est_fin_none` (ESTABLISHED only without a queued
FIN, `synAckedRow_established_fin_none`), `rx_shift_eq`, `retrans_limits_wf`,
`syn_una_iss_sync`, `ts_offset_sync`, `receive_shift_sync`, `pre_sync_clean`,
`rtt_min_floor`, `active_open_syn_due` and `pending_reset_tracked`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataProcText (ArriveTextOpenPost TakeTextBytesPost)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoRow

private theorem bool_split {P : Prop} {b : Bool} (hT : b = true → P) (hF : b = false → P) : P := by
  cases b
  · exact hF rfl
  · exact hT rfl

/-- **The row the ACK check leaves** (`arrive_ack_with` on the SYN-RECEIVED
row, `TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage` then
`accept_ack` on `synAckedRow`): ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 (FIN-WAIT-2
only when the ACK covers a FIN we sent), ESTABLISHED only with no FIN queued,
SND.UNA past the old one, and the old row's FIN, reports, reset, R2, timestamp
offset, ends, agreement, RTT settings, ISS and receive side. -/
theorem synRecv_go_ack_row {M B E Rw Ow Ls : Type}
    {mem : memory.Memory M B E Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
    (c2.state = .Established → c2.send.fin = .None) ∧
    (c2.state = .FinWait2 → c.send.fin ≠ .None ∧ c.send.fin ≠ .Queued) ∧
    c2.send.fin = c.send.fin ∧ c2.reports = c.reports ∧ c2.reset = c.reset ∧
    c2.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    c2.send_cold.ts_offset = c.send_cold.ts_offset ∧ c2.ends = c.ends ∧ c2.agreed = c.agreed ∧
    c2.rtt_config = c.rtt_config ∧ c2.send.iss = c.send.iss ∧
    c.send.una.val < c2.send.una.val ∧ c2.recv = c.recv ∧ ColdMaskSound c2 := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, -, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val := by
    by_contra h
    have := hout (Or.inl (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := by
    by_contra h
    have := hout (Or.inr (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle hin1 hin2 (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  rw [hacc] at hgo
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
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
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have hcms2 : ColdMaskSound next' := core.1
  obtain ⟨-, -, -, -, hcfg2, -, -, -, -, hiss2, huna2, -, -, -, hrecv2, -, hends2, hagr2,
    -, -, -, -, -, -, -, -, -, -, -, -, hreset2, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -, -, afterAck⟩ := core
  dsimp only at afterAck
  have h2 : (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
      (c2.state = .Established → opened.state = .Established) ∧
      (c2.state = .FinWait2 → c.send.fin ≠ .None ∧ c.send.fin ≠ .Queued) ∧
      c2.send.fin = opened.send.fin ∧ c2.reports = opened.reports := by
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := afterAck.1 done
      refine ⟨?_, fun hE => ?_, fun hW => ?_, hfin2, hrep⟩
      · rw [hs]
        rcases openedState with e | f
        · exact Or.inl e
        · exact Or.inr (Or.inl f)
      · rw [hs] at hE; exact hE
      · exfalso
        rw [hs] at hW
        rcases openedState with e | e <;> rw [hW] at e <;> cases e
    | true =>
      have sent : c.send.fin ≠ .None ∧ c.send.fin ≠ .Queued := by
        constructor <;> intro hf <;>
          (have hf' : opened.send.fin = _ := hf; rw [hf'] at done; simp at done)
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        exact ⟨by rw [hs]; exact Or.inl established, fun _ => established, fun _ => sent, hfin2, hrep⟩
      · obtain ⟨-, hs, -, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).1 waiting
        refine ⟨by rw [hs]; exact Or.inr (Or.inr rfl), fun hE => ?_, fun _ => sent, hfin2, hrep⟩
        rw [hs] at hE; cases hE
  refine ⟨h2.1, fun hE => ?_, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, ?_⟩
  · rw [h2.2.2.2.1]
    exact TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_established_fin_none c w mw wl1 ack cm
      (h2.2.1 hE)
  · rw [sameNext]
    refine ⟨hreset2, hr2s2, htso2, hends2, hagr2, hcfg2, hiss2, ?_, hrecv2, hcms2⟩
    rw [huna2]
    simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
    exact advancing

#print axioms synRecv_go_ack_row

open TcpLayerTopCloseArriveFinTake (FinTailKeep) in
/-- **The receive tail of the processed SYN-RECEIVED row, with or without
<FIN>** (`TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape` without FIN,
`open_tail_shape_fin` and `fin_tail_row` with it): the steps before the text
stage, the text stage from `c5` to `c6` keeping `FinTailKeep` and the receive
ring's size, the state kept with no peer FIN taken, or, on a FIN taken in
order, CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1 (our FIN not
sent, `ownFin`), and the final `owes` step. -/
theorem synRecv_go_tail_out {M B E Rw Ow Ls : Type}
    {mem : memory.Memory M B E Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hack : seg.header.flags.ack = true)
    (ownFin : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now = ok c3 ∧
      (rxInWin c seg = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c3 sg = ok c4) ∧
      ((rxInWin c seg = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c seg = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      FinTailKeep c5 c6 ∧
      ((bufLaw laws).view c6.recv_buffer.storage).length =
        ((bufLaw laws).view c.recv_buffer.storage).length ∧
      ((c6.state = c5.state ∧ c6.recv.fin = false) ∨
        (seg.header.flags.fin = true ∧
          ((c5.state = .Established ∧ c6.state = .CloseWait) ∨
            (c5.state = .FinWait1 ∧ c6.state = .Closing)) ∧ c6.recv.fin = true)) ∧
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      (c5.recv.next.val ≤ c6.recv.next.val ∧
        c5.recv.edge.val - c6.recv.next.val ≤
          ((bufLaw laws).view c5.recv_buffer.storage).length - c6.recv_buffer.len.val ∧
        c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1 ∧
        ((c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val) →
          c6.timers.ack ≠ seq.FAR → 0 < c6.recv.unacknowledged.val) ∧
        ((c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val) →
          (c5.ack_owed = true → c6.ack_owed = true) ∧
          (c6.ack_owed = true ∨
            ((c6.timers.ack = c5.timers.ack ∨
                (c5.timers.ack = seq.FAR ∧ c6.timers.ack ≠ seq.FAR ∧
                  c6.timers.ack.val = min (c5.now.val + c5.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
              (c6.recv.next ≠ c5.recv.next → c6.timers.ack ≠ c5.timers.ack))))) ∧
      ((rxInWin c seg = true ∧ ∃ u : U64, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
          c' = { c6 with owes := c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u }) ∨
       (rxInWin c seg = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true })) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  have nxtEdge := (hConnected connected).next_le_edge
  have edgeLimit := (hConnected connected).edge_lt_limit
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨h2st, -, h2fw2, h2fin, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
    synRecv_go_ack_row state wf hgo
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 := by
      rcases h2st with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        obtain ⟨n, q⟩ := h2fw2 h
        rcases ownFin hfin with e | e
        · exact n e
        · exact q e
    obtain ⟨hreply, c3, c4, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
      -, run6, run0, post0, -, hcase, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack
        hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv h2cms
    obtain ⟨hc5s, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
    have h5send : c5.send = c2.send := by rw [hc5s]
    have hstate5 : (c5.state = .Established ∨ c5.state = .FinWait1) ∧
        (c5.send.fin = .None ∨ c5.send.fin = .Queued) := by
      rw [h5st, h5send, h2fin]; exact ⟨h2st', ownFin hfin⟩
    have edge5 : c5.recv.edge.val < seq.LIMIT.val := by rw [h5recv]; exact edge
    obtain ⟨keep, hlen6, hst6⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.fin_tail_row (bufLaw laws) (runsLaw laws) hstate5 post0
        hcase edge5
    have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, h5fin]
      exact hnoKept
    have ackT := TcpLayerTopHandshakeSynRecvGoTail.fin_tail_ack (bufLaw laws) (runsLaw laws)
      hstate5 noKept5 run0 post0 hcase edge5 (by rw [h5recv, h5buf]; exact hroom)
    refine ⟨hreply, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin, keep,
      by rw [hlen6, h5buf], ?_, run6, ackT, hfinal⟩
    rcases hst6 with ⟨e, f⟩ | ⟨h, f⟩
    · exact Or.inl ⟨e, by rw [f, h5recv]; exact hrfin⟩
    · exact Or.inr ⟨hfin, h, f⟩
  · obtain ⟨hreply, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
      hc6, post, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv
    have kp := TcpLayerTopCloseArriveFinTake.finTakeKeep_of_post _ _ _ _ (bufLaw laws)
      (runsLaw laws) post
    have post' := post
    dsimp only [ArriveTextOpenPost] at post'
    obtain ⟨shape6, -, -, -, -, -, -, take⟩ := post'
    dsimp only [TakeTextBytesPost] at take
    obtain ⟨-, -, hlen6, -, hn6, hle6, hblen6, -⟩ := take
    have room6 : c5.recv.edge.val - c6.recv.next.val ≤
        ((bufLaw laws).view c5.recv_buffer.storage).length - c6.recv_buffer.len.val := by
      have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
          ((bufLaw laws).view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
        rw [h5recv, h5buf]; exact hroom
      omega
    have e6 : c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin ∧ c6.idle = c5.idle ∧
        c6.tw_at_far = c5.tw_at_far ∧ c6.keep_alive_at = c5.keep_alive_at ∧
        c6.user_timeout_at = c5.user_timeout_at := by
      rw [shape6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have keep : FinTailKeep c5 c6 :=
      ⟨TcpLayerTopCloseArriveFinTake.textFrame_tail shape6, kp.retransmit, kp.time_wait,
        kp.persist, kp.close, e6.2.2.1, e6.2.2.2.1,
        Or.inl ⟨Or.inl e6.1, kp.idle, e6.2.2.2.2.1, e6.2.2.2.2.2, kp.wake⟩⟩
    have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, h5fin]
      exact hnoKept
    have h5open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
      rw [h5st]; exact h2st
    have h6open : c6.state ≠ .Closed := by
      rw [e6.1]; rcases h5open with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hfinF : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false := by
      rw [← hseg.flags]; exact hfin
    have arm := fun (hU : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val) =>
      TcpLayerTopDataGeneralGo.arrive_text_arm_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        h5open (Or.inl noKept5) hfinF hU hc6 h6open
    have unack := TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      h5open noKept5 hfinF hc6 h6open
    refine ⟨hreply, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin, keep,
      by rw [hlen6, h5buf], Or.inl ⟨e6.1, by rw [e6.2.1, h5recv]; exact hrfin⟩, hc6,
      ⟨hn6, room6, unack, fun hU => (arm hU).2.2.2.2.1, fun hU => ⟨(arm hU).2.2.1, ?_⟩⟩, hfinal⟩
    by_cases ho : c6.ack_owed = true
    · exact Or.inl ho
    · exact Or.inr ⟨(arm hU).2.2.2.1, fun hn => ((arm hU).2.2.2.2.2 hn).resolve_left ho⟩

#print axioms synRecv_go_tail_out

/-- **The FIN arm of `synRecv_go_row_clauses`** (scaffold): the same conclusion for a segment carrying <FIN>. -/
theorem synRecv_go_row_clauses_fin {M B E Rw Ow Ls : Type}
    {mem : memory.Memory M B E Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (unaIss : c.send.una = c.send.iss)
    (ownFin : c.send.fin = .None ∨ c.send.fin = .Queued)
    -- the old row's clauses
    (old_reset : c.reset = conn.Reset.None)
    (old_close : c.reports.close = conn.CloseReport.None)
    (old_shift : tcpShiftFor ((bufLaw laws).view c.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (old_r2 : c.retrans.r2_syn_ms = 180000#u64)
    (old_ts : let net := match c.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c.ends.local_port.val)
          (UInt16.ofNat c.ends.remote_port.val)) % 4294967296)
    (old_rs : c.agreed.receive_shift.val =
        (match c.state, c.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0))
    (old_cfg : 1000 ≤ c.rtt_config.minimum.val ∧
      c.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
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
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    reply = .None ∧
    (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing) ∧
    c'.send.iss = c.send.iss ∧ c.send.una.val < c'.send.una.val ∧
    -- RowsInv, at the slot
    (c'.state ≠ .Closed → c'.reset = conn.Reset.None) ∧
    (c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None) ∧
    (c'.state = .Established → c'.send.fin = .None) ∧
    (c'.state = .Established → c'.recv.fin = false) ∧
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨
          c'.state = .Closing)) ∧
    (HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296) ∧
    (HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0)) ∧
    ((c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize)) ∧
    -- NotBeforeInv, at the slot
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    -- DueInv, at the slot
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  have nxtEdge := (hConnected connected).next_le_edge
  have edgeLimit := (hConnected connected).edge_lt_limit
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨h2st, h2est, h2fw2, h2fin, h2rep, h2reset, h2r2, h2ts, h2ends, h2agr, h2cfg, h2iss,
    h2una, h2recv, h2cms⟩ := synRecv_go_ack_row state wf hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 := by
    rcases h2st with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨n, q⟩ := h2fw2 h
      rcases ownFin with e | e
      · exact n e
      · exact q e
  -- The receive tail, its text stage split over the FIN.
  obtain ⟨hreply, c3, c4, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, -, -, -,
    -, -, post0, -, hcase, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack
      hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv h2cms
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have h5send : c5.send = c2.send := by rw [hc5s]
  have hstate5 : (c5.state = .Established ∨ c5.state = .FinWait1) ∧
      (c5.send.fin = .None ∨ c5.send.fin = .Queued) := by
    rw [h5st, h5send, h2fin]; exact ⟨h2st', ownFin⟩
  have edge5 : c5.recv.edge.val < seq.LIMIT.val := by rw [h5recv]; exact edge
  obtain ⟨keep, hlen6, hst6⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.fin_tail_row (bufLaw laws) (runsLaw laws) hstate5 post0
      hcase edge5
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  have frame6 := keep.frame
  unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame6
  have k' : c'.reset = c2.reset ∧ c'.send = c2.send ∧ c'.retrans = c2.retrans ∧
      c'.send_cold = c2.send_cold ∧ c'.ends = c2.ends ∧ c'.agreed = c2.agreed ∧
      c'.rtt_config = c2.rtt_config := by
    rw [hc', frame6, hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs' : c'.state = c6.state := by rw [hc']
  have hrf' : c'.recv.fin = c6.recv.fin := by rw [hc']
  have h5fin : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  have hstE : (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .CloseWait ∨
      c'.state = .Closing) ∧ (c'.state = .Established → c2.state = .Established ∧
        c'.recv.fin = false) := by
    rw [hs', hrf']
    rcases hst6 with ⟨e, f⟩ | ⟨h56, -⟩
    · rw [e, f, h5st]
      refine ⟨h2st'.elim Or.inl (fun h => Or.inr (Or.inl h)), fun h => ⟨h, h5fin⟩⟩
    · rcases h56 with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => nomatch h⟩
      · rw [e]; exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => nomatch h⟩
  have hclose' : c'.reports.close = c.reports.close := by
    have e : c'.reports.close = c6.reports.close := by rw [hc']
    have e5 : c5.reports = c2.reports := by rw [hc5s]
    rw [e, keep.close, e5, h2rep]
  have hbuf' : ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length := by
    have e : c'.recv_buffer = c6.recv_buffer := by rw [hc']
    rw [e, hlen6, h5buf]
  have hiss' : c'.send.iss = c.send.iss := by rw [k'.2.1]; exact h2iss
  have hlt : c.send.una.val < c'.send.una.val := by rw [k'.2.1]; exact h2una
  refine ⟨hreply, ?_, hiss', hlt, fun _ => ?_, fun _ => ?_, fun h => ?_, fun h => (hstE.2 h).2,
    ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rcases hstE.1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rw [k'.1, h2reset]; exact old_reset
  · rw [hclose']; exact old_close
  · rw [k'.2.1]; exact h2est (hstE.2 h).1
  · rw [hbuf']; exact old_shift
  · rw [k'.2.2.1, h2r2]; exact old_r2
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso
      rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
    · exfalso
      have hv := congrArg UScalar.val h
      rw [hiss', ← unaIss] at hv
      omega
  · have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by
      rw [k'.2.2.2.1]; exact h2ts
    have eends : c'.ends = c.ends := k'.2.2.2.2.1.trans h2ends
    simp only [ets, eends]
    exact old_ts
  · have eagr : c'.agreed = c.agreed := k'.2.2.2.2.2.1.trans h2agr
    rw [eagr]
    revert old_rs
    rw [hst]
    rcases hstE.1 with h | h | h | h <;> rw [h] <;> cases c.agreed.scaling <;> exact id
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exfalso <;>
      rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  · rw [k'.2.2.2.2.2.2, h2cfg]; exact old_cfg
  · exfalso
    rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  · exfalso
    apply h
    rw [k'.1, h2reset]; exact old_reset

/-- **The row clauses of the processed SYN-RECEIVED row** (see the module
comment). The old row `c` (the slot's row with its clock step) meets the
clauses given as `old_*`; the receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_row_clauses {M B E Rw Ow Ls : Type}
    {mem : memory.Memory M B E Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (unaIss : c.send.una = c.send.iss)
    -- the old row's clauses
    (old_reset : c.reset = conn.Reset.None)
    (old_close : c.reports.close = conn.CloseReport.None)
    (old_shift : tcpShiftFor ((bufLaw laws).view c.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (old_r2 : c.retrans.r2_syn_ms = 180000#u64)
    (old_ts : let net := match c.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c.ends.local_port.val)
          (UInt16.ofNat c.ends.remote_port.val)) % 4294967296)
    (old_rs : c.agreed.receive_shift.val =
        (match c.state, c.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0))
    (old_cfg : 1000 ≤ c.rtt_config.minimum.val ∧
      c.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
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
    (hack : seg.header.flags.ack = true)
    (ownFin : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    reply = .None ∧
    (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing) ∧
    c'.send.iss = c.send.iss ∧ c.send.una.val < c'.send.una.val ∧
    -- RowsInv, at the slot
    (c'.state ≠ .Closed → c'.reset = conn.Reset.None) ∧
    (c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None) ∧
    (c'.state = .Established → c'.send.fin = .None) ∧
    (c'.state = .Established → c'.recv.fin = false) ∧
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨
          c'.state = .Closing)) ∧
    (HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296) ∧
    (HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0)) ∧
    ((c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize)) ∧
    -- NotBeforeInv, at the slot
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    -- DueInv, at the slot
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_row_clauses_fin state wf unaIss (ownFin hfin) old_reset old_close old_shift old_r2 old_ts
      old_rs old_cfg hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes
      hgo hrun
  · have hst : c.state = .SynReceived := state
    have connected : HasFourTuple c.state := by rw [hst]; trivial
    have wf0 := wf
    unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
    obtain ⟨recvRing, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
    obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
      nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
      hConnected connected
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    -- The ACK check: an advancing ACK, through `synAckedRow`.
    obtain ⟨ack, -, hout, hle, hadv⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
        (by rw [limit] at recvLimit; exact recvLimit) shift
    have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val := by
      by_contra h
      have := hout (Or.inl (by omega))
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have hin2 : ack.val ≤ c.incarnation.send.max.val := by
      by_contra h
      have := hout (Or.inr (by omega))
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have advancing : c.incarnation.send.una.val < ack.val := by
      by_contra h
      have := hle hin1 hin2 (by omega)
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
    rw [hacc] at hgo
    -- `accept_ack` on the opened row.
    let opened := synAckedRow c w mw wl1 ack cm
    have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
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
        (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
        (by rcases openedState with e | f
            · exact Or.inl e
            · exact Or.inr (Or.inl f))
        mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
    obtain ⟨-, -, -, -, hcfg2, -, -, -, -, hiss2, huna2, -, -, -, hrecv2, -, hends2, hagr2,
      -, -, -, -, -, -, -, -, -, -, -, -, hreset2, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -, -, afterAck⟩ := core
    dsimp only at afterAck
    -- `c2` is `next'`: its state, FIN and reports.
    have h2 : (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
        (c2.state = .Established → opened.state = .Established) ∧
        c2.send.fin = opened.send.fin ∧ c2.reports = opened.reports := by
      rw [sameNext]
      cases done : (match opened.send.fin with
          | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
          | _ => false) with
      | false =>
        obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := afterAck.1 done
        refine ⟨?_, fun hE => ?_, hfin2, hrep⟩
        · rw [hs]
          rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f)
        · rw [hs] at hE; exact hE
      | true =>
        rcases openedState with established | waiting
        · obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
            (by rw [established]; nofun) (by rw [established]; nofun)
          exact ⟨by rw [hs]; exact Or.inl established, fun _ => established, hfin2, hrep⟩
        · obtain ⟨-, hs, -, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).1 waiting
          refine ⟨by rw [hs]; exact Or.inr (Or.inr rfl), fun hE => ?_, hfin2, hrep⟩
          rw [hs] at hE; cases hE
    have k2 : c2.reset = c.reset ∧ c2.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c2.send_cold.ts_offset = c.send_cold.ts_offset ∧ c2.ends = c.ends ∧ c2.agreed = c.agreed ∧
        c2.rtt_config = c.rtt_config ∧ c2.send.iss = c.send.iss ∧ c2.send.una = ack ∧
        c2.recv = c.recv := by
      rw [sameNext]
      refine ⟨hreset2, hr2s2, htso2, hends2, hagr2, hcfg2, hiss2, ?_, hrecv2⟩
      rw [huna2]
      simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
    -- The receive tail.
    obtain ⟨hreply, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, h5buf, -, -, -, post,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes
        (by rw [hacc]; exact hgo) hrun h2.1 k2.2.2.2.2.2.2.2.2
    have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
      rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
    obtain ⟨hc5s, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [k2.2.2.2.2.2.2.2.2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
    have post' := post
    dsimp only [ArriveTextOpenPost] at post'
    obtain ⟨shape6, -, -, -, -, hnT, hnF, take⟩ := post'
    dsimp only [TakeTextBytesPost] at take
    obtain ⟨-, -, hlen6, -⟩ := take
    -- What the processed row keeps.
    have k' : c'.state = c2.state ∧ c'.reset = c2.reset ∧ c'.send = c2.send ∧
        c'.retrans = c2.retrans ∧ c'.send_cold = c2.send_cold ∧ c'.ends = c2.ends ∧
        c'.agreed = c2.agreed ∧ c'.rtt_config = c2.rtt_config := by
      rw [hc', shape6, hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hclose' : c'.reports.close = c2.reports.close := by
      have e5 : c5.reports = c2.reports := by rw [hc5s]
      have e6 : c6.reports.close = c5.reports.close :=
        bool_split (fun h => congrArg (fun r => r.close) (hnT h).1)
          (fun h => congrArg (fun r => r.close) (hnF h))
      rw [hc']; exact e6.trans (congrArg (fun r => r.close) e5)
    have hbuf' : ((bufLaw laws).view c'.recv_buffer.storage).length =
        ((bufLaw laws).view c.recv_buffer.storage).length := by
      have e : c'.recv_buffer = c6.recv_buffer := by rw [hc']
      rw [e, hlen6, h5buf]
    have hst' : c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 := by
      rw [k'.1]; exact h2.1
    have hiss' : c'.send.iss = c.send.iss := by rw [k'.2.2.1]; exact k2.2.2.2.2.2.2.1
    have huna' : c'.send.una = ack := by rw [k'.2.2.1]; exact k2.2.2.2.2.2.2.2.1
    have hlt : c.send.una.val < c'.send.una.val := by rw [huna']; exact advancing
    -- No FIN in the segment: RCV.FIN is the old row's through the ACK check, the pre-text
    -- stages and the text stage.
    have hrfin' : c'.recv.fin = false := by
      have e : c'.recv = c6.recv := by rw [hc']
      have e6 : c6.recv.fin = c5.recv.fin := by rw [shape6]
      have e5 : c5.recv = c2.recv := by rw [hc5s]
      rw [e, e6, e5, k2.2.2.2.2.2.2.2.2]; exact hrfin
    refine ⟨hreply, (hst'.elim Or.inl
      (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h))))), hiss', hlt, fun _ => ?_, fun _ => ?_, fun h => ?_, fun _ => hrfin', ?_, ?_,
      fun _ => ?_,
      fun _ => ?_, fun _ => ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · rw [k'.2.1, k2.1]; exact old_reset
    · rw [hclose', h2.2.2.2]; exact old_close
    · -- ESTABLISHED only from an opened ESTABLISHED row, which has no FIN queued
      rw [k'.2.2.1, h2.2.2.1]
      exact TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_established_fin_none c w mw wl1 ack cm
        (h2.2.1 (k'.1.symm.trans h))
    · rw [hbuf']; exact old_shift
    · rw [k'.2.2.2.1, k2.2.1]; exact old_r2
    · -- SND.UNA is past ISS
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        rcases hst' with h' | h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
      · exfalso
        have hv := congrArg UScalar.val h
        rw [hiss', ← unaIss] at hv
        omega
    · have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by
        rw [k'.2.2.2.2.1]; exact k2.2.2.1
      have eends : c'.ends = c.ends := k'.2.2.2.2.2.1.trans k2.2.2.2.1
      simp only [ets, eends]
      exact old_ts
    · have eagr : c'.agreed = c.agreed := k'.2.2.2.2.2.2.1.trans k2.2.2.2.2.1
      rw [eagr]
      revert old_rs
      rw [hst]
      rcases hst' with h | h | h <;> rw [h] <;> cases c.agreed.scaling <;> exact id
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exfalso <;>
        rcases hst' with h' | h' | h' <;> rw [h'] at h <;> cases h
    · rw [k'.2.2.2.2.2.2.2, k2.2.2.2.2.2.1]; exact old_cfg
    · exfalso
      rcases hst' with h' | h' | h' <;> rw [h'] at h <;> cases h
    · exfalso
      apply h
      rw [k'.2.1, k2.1]; exact old_reset

#print axioms synRecv_go_row_clauses

end TcpLayerTopHandshakeSynRecvGoRow
