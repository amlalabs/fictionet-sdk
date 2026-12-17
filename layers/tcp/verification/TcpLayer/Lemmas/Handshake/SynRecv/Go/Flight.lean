import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields

/-! # The flight table of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoFlight`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: the ACK of our
SYN enters ESTABLISHED and continues processing. The native run is
`accept_ack` on `synAckedRow` (which keeps the table), then the receive tail
(`synRecv_go_send`'s walk).

* `acknowledge_idle`: `Flight::acknowledge` on a table with no retry armed
  (`has_retry() && …`) returns it unchanged.
* `synRecv_go_flight_post`: the ACK stage writes the table only through
  `Flight::acknowledge` with the advancing SEG.ACK and leaves it well formed
  (`AckInRange.flight_stage`), and the receive tail keeps it, the send record
  and the send buffer (`pre_text_shape_any`, `TailFrame` and the final row). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoFlight

/-- `Flight::acknowledge` is `has_retry() && acknowledge_retry(una)`: with no
retry armed it returns the table unchanged. -/
theorem acknowledge_idle {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (f : flight.Flight E) (una : U64) (idle : f.retry_end = 0#u64) :
    flight.Flight.acknowledge eR eM f una = ok (false, f) := by
  unfold flight.Flight.acknowledge flight.Flight.has_retry
  simp [idle]

#print axioms acknowledge_idle

/-- **The table of the processed SYN-RECEIVED row**: `Flight::acknowledge`
on the old table with the advancing SEG.ACK, and the table is well formed
against the new row's send positions and send buffer: the ACK stage leaves
it so (`AcceptAckFlightPost.afterFin`) and the receive tail keeps the table,
the send record and the send buffer. The premises are `synRecv_go_send`'s. -/
theorem synRecv_go_flight_post {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    (∃ (ack : U64) (pending : Bool),
      flight.Flight.acknowledge mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c.flight ack = ok (pending, c'.flight)) ∧
      FlightSlotWf (runsLaw laws) c'.flight c'.send.iss c'.send.una c'.send.max
        c'.send_buffer.len := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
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
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack, -, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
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
  -- `accept_ack` on the opened row.
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flightSpan : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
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
      mask sendRing (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flightSpan
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have afterAck := core
  -- `c2` is `next'`: its state.
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    have aa := afterAck.fin_transition
    dsimp only at aa
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := aa.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (aa.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (aa.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  have notClosed : c2.state ≠ .Closed := by
    rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
  have hcms2 : ColdMaskSound c2 := by rw [sameNext]; exact core.1
  have hrecv2 : c2.recv = c.recv := by rw [sameNext]; exact core.recv_kept
  -- The ACK stage's table: `Flight::acknowledge` with the advancing SEG.ACK.
  obtain ⟨pending, run⟩ : ∃ pending : Bool,
      flight.Flight.acknowledge mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c.flight ack = ok (pending, c2.flight) := by
    obtain ⟨beforeFin, post, same⟩ := core.flight_stage
    obtain ⟨acknowledged, stage, tracked⟩ := post.acknowledgement
    have kept : c2.flight = acknowledged.flight := by
      rw [sameNext]; exact (same (by rw [← sameNext]; exact notClosed)).2.trans tracked
    have changes := stage.changes
    have adv : opened.send.una.val < ack.val := advancing
    simp only [adv, ↓reduceIte] at changes
    obtain ⟨pending, ackRun, -⟩ := changes
    exact ⟨pending, by rw [kept]; exact ackRun⟩
  -- The receive tail keeps the table.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -,
    frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame 
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf (by rw [hacc]; exact hgo))
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes
      (by rw [hacc]; exact hgo) hrun h2 hrecv2 (fun _ => hcms2)
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have tail : c'.flight = c2.flight ∧ c'.send = c2.send ∧ c'.send_buffer = c2.send_buffer := by
    have last := congrArg
      (fun row : conn.Conn B E => (row.flight, row.send, row.send_buffer)) hc'
    change (c'.flight, c'.send, c'.send_buffer) = (c6.flight, c6.send, c6.send_buffer) at last
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame
    rw [frame, hc5s] at last
    exact ⟨congrArg (·.1) last, congrArg (·.2.1) last, congrArg (·.2.2) last⟩
  -- The ACK stage leaves the table well formed (`AcceptAckFlightPost.afterFin`).
  have afterFin : PlanningFlightWf (runsLaw laws) c2 := by
    obtain ⟨_, post, -⟩ := core.flight_stage
    rw [sameNext]
    exact post.afterFin
  refine ⟨⟨ack, pending, by rw [tail.1]; exact run⟩, ?_⟩
  rw [tail.1, tail.2.1, tail.2.2]
  exact afterFin.slot

#print axioms synRecv_go_flight_post

end TcpLayerTopHandshakeSynRecvGoFlight
