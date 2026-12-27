import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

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

/-- **The FIN arm of `synRecv_go_row_clauses`**: the same conclusion for a segment carrying <FIN>. -/
theorem synRecv_go_row_clauses_fin {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (unaIss : c.send.una = c.send.iss)
    (ownFin : c.send.fin = .None ∨ c.send.fin = .Queued)
    -- the old row's clauses
    (old : RowClauses laws config key c)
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
    -- the new row's cold mask and SND.MAX, which the caller has
    (cold : ColdMaskSound c')
    (sendMax : HasFourTuple c'.state →
      c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
        (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    reply = .None ∧
    (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing) ∧
    c'.send.iss = c.send.iss ∧ c.send.una.val < c'.send.una.val ∧
    RowClauses laws config key c' ∧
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
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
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
  obtain ⟨hreply, c3, c4, p, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, -, -, -,
    -, -, post0, -, hcase, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.past_tail_fin
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst past hack
      hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv h2cms
  obtain ⟨hc5s, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have h5send : c5.send = c2.send := by rw [hc5s]
  have hstate5 : (c5.state = .Established ∨ c5.state = .FinWait1) ∧
      (c5.send.fin = .None ∨ c5.send.fin = .Queued) := by
    rw [h5st, h5send, h2fin]; exact ⟨h2st', ownFin⟩
  have edge5 : c5.recv.edge.val < seq.LIMIT.val := by rw [h5recv]; exact edge
  obtain ⟨keep, hlen6, hst6⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.fin_tail_row (bufLaw laws) (runsLaw laws) hstate5 post0
      hcase edge5
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  have frame6 := keep.frame
  unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame6
  have k' : c'.reset = c2.reset ∧ c'.send = c2.send ∧ c'.retrans = c2.retrans ∧
      c'.next_rtt_config = c2.next_rtt_config ∧
      c'.send_cold = c2.send_cold ∧ c'.ends = c2.ends ∧
      c'.agreed = TcpLayerOldSyn.agreedAfter sg c2.agreed ∧
      c'.rtt_config = c2.rtt_config := by
    rw [hc', frame6, hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  have old_reset : c.reset = conn.Reset.None :=
    old.live_no_reset (fun h => nomatch state.symm.trans h)
  refine ⟨hreply, ?_, hiss', hlt, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rcases hstE.1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · refine old.frame [.coldMask, .coldTx, .coldRx, .state, .reset, .closeReport, .sendFin,
        .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext, .recvEdge, .recvStorage,
        .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen, .offerTimestamps,
        .activeTsOffer, .stamps] ?_ ?_
    · row_same
      case r2Syn => rw [k'.2.2.1, h2r2.1]
      case nextRttConfig => rw [k'.2.2.2.1, h2r2.2]
    · row_rest
      case coldMaskSound => exact cold
      case liveNoReset => intro _; rw [k'.1, h2reset]; exact old_reset
      case liveNoCloseReport =>
        intro _; rw [hclose']
        exact old.live_no_close_report (fun h => nomatch state.symm.trans h)
      case estFinNone => intro h; rw [k'.2.1]; exact h2est (hstE.2 h).1
      case closedFinNone =>
        intro h; rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
      case issLt =>
        rw [hiss']; exact old.iss_lt
      case estRecvFin => exact fun h => (hstE.2 h).2
      case rxShiftEq => rw [hbuf']; exact old.rx_shift_eq
      case synUnaIssSync =>
        intro _
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exfalso
          rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
        · exfalso
          have hv := congrArg UScalar.val h
          rw [hiss', ← unaIss] at hv
          omega
      case tsOffsetSync =>
        have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by
          rw [k'.2.2.2.2.1]; exact h2ts
        have eends : c'.ends = c.ends := k'.2.2.2.2.2.1.trans h2ends
        have eagr : c'.agreed =
            { c.agreed with ecn := (TcpLayerOldSyn.agreedAfter sg c.agreed).ecn } := by
          rw [k'.2.2.2.2.2.2.1, h2agr]; exact TcpLayerOldSyn.agreedAfter_ecn sg c.agreed
        exact old.ts_offset_sync.of_stamps (fun _ => connected)
          (by rcases hstE.1 with h | h | h | h <;> rw [h] <;> nofun) eends ets (by rw [eagr])
      case receiveShiftSync =>
        intro _
        have old_rs := old.receive_shift_sync connected
        have eagr : c'.agreed =
            { c.agreed with ecn := (TcpLayerOldSyn.agreedAfter sg c.agreed).ecn } := by
          rw [k'.2.2.2.2.2.2.1, h2agr]; exact TcpLayerOldSyn.agreedAfter_ecn sg c.agreed
        rw [eagr]
        revert old_rs
        rw [hst]
        rcases hstE.1 with h | h | h | h <;> rw [h] <;> cases c.agreed.scaling <;> exact id
      case preSyncClean =>
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exfalso <;>
          rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
      case sendMaxLeBuf => exact sendMax
  · rw [k'.2.2.2.2.2.2.2, h2cfg]; exact old_cfg
  · exfalso
    rcases hstE.1 with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  · exfalso
    apply h
    rw [k'.1, h2reset]; exact old_reset

/-- **The row clauses of the processed SYN-RECEIVED row** (see the module
comment). The old row `c` (the slot's row with its clock step) meets the
clauses `old`; the receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_row_clauses {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (unaIss : c.send.una = c.send.iss)
    -- the old row's clauses
    (old : RowClauses laws config key c)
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
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the new row's cold mask and SND.MAX, which the caller has
    (cold : ColdMaskSound c')
    (sendMax : HasFourTuple c'.state →
      c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
        (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) :
    reply = .None ∧
    (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing) ∧
    c'.send.iss = c.send.iss ∧ c.send.una.val < c'.send.una.val ∧
    RowClauses laws config key c' ∧
    -- NotBeforeInv, at the slot
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    -- DueInv, at the slot
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_row_clauses_fin state wf unaIss (ownFin hfin) old old_cfg hlo hwnd hruns hroom
      hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes hgo hrun cold sendMax
  · have hst : c.state = .SynReceived := state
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
        mask sendRing
        (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
    have inRangeFacts := core
    have hcfg2 := inRangeFacts.rtt_config_kept
    have hiss2 := inRangeFacts.iss_kept
    have huna2 := inRangeFacts.una_after
    have hrecv2 := inRangeFacts.recv_kept
    have hends2 := inRangeFacts.ends_kept
    have hagr2 := inRangeFacts.agreed_kept
    have hreset2 := inRangeFacts.reset_kept
    have hr2s2 := inRangeFacts.r2_syn_ms_kept
    have htso2 := inRangeFacts.ts_bytes_offset_kept
    have hnrc2 := inRangeFacts.next_rtt_config_kept
    have afterAck := inRangeFacts.fin_transition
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
        obtain ⟨-, hs, -, hrep, hfin2, -⟩ := afterAck.1 done
        refine ⟨?_, fun hE => ?_, hfin2, hrep⟩
        · rw [hs]
          rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f)
        · rw [hs] at hE; exact hE
      | true =>
        rcases openedState with established | waiting
        · obtain ⟨-, hs, -, hrep, hfin2, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
            (by rw [established]; nofun) (by rw [established]; nofun)
          exact ⟨by rw [hs]; exact Or.inl established, fun _ => established, hfin2, hrep⟩
        · obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).1 waiting
          refine ⟨by rw [hs]; exact Or.inr (Or.inr rfl), fun hE => ?_, hfin2, hrep⟩
          rw [hs] at hE; cases hE
    have k2 : c2.reset = c.reset ∧ c2.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c2.next_rtt_config = c.next_rtt_config ∧
        c2.send_cold.ts_offset = c.send_cold.ts_offset ∧ c2.ends = c.ends ∧ c2.agreed = c.agreed ∧
        c2.rtt_config = c.rtt_config ∧ c2.send.iss = c.send.iss ∧ c2.send.una = ack ∧
        c2.recv = c.recv := by
      rw [sameNext]
      refine ⟨hreset2, hr2s2, hnrc2, htso2, hends2, hagr2, hcfg2, hiss2, ?_, hrecv2⟩
      rw [huna2]
      simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
    -- The receive tail.
    obtain ⟨hreply, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, -, h5buf, -, -, -, post,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf (by rw [hacc]; exact hgo))
        (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes
        (by rw [hacc]; exact hgo) hrun h2.1 k2.2.2.2.2.2.2.2.2.2
    have hc' : c' = { c6 with
        incarnation.ack_owed := c'.incarnation.ack_owed
        incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
        owes := c'.owes } :=
      TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
    obtain ⟨hc5s, -⟩ :=
      TcpLayerOldSyn.entered_shape (c2 := c2)
        (by rw [k2.2.2.2.2.2.2.2.2.2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
    have post' := post
    dsimp only [ArriveTextOpenPost] at post'
    obtain ⟨shape6, -, -, -, -, hnT, hnF, take⟩ := post'
    have hlen6 := take.storage
    dsimp only at hlen6
    -- What the processed row keeps.
    have k' : c'.state = c2.state ∧ c'.reset = c2.reset ∧ c'.send = c2.send ∧
        c'.retrans = c2.retrans ∧ c'.next_rtt_config = c2.next_rtt_config ∧
        c'.send_cold = c2.send_cold ∧ c'.ends = c2.ends ∧
        c'.agreed = TcpLayerOldSyn.agreedAfter sg c2.agreed ∧ c'.rtt_config = c2.rtt_config := by
      rw [hc', shape6, hc5s]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    have hiss' : c'.send.iss = c.send.iss := by rw [k'.2.2.1]; exact k2.2.2.2.2.2.2.2.1
    have huna' : c'.send.una = ack := by rw [k'.2.2.1]; exact k2.2.2.2.2.2.2.2.2.1
    have hlt : c.send.una.val < c'.send.una.val := by rw [huna']; exact advancing
    -- No FIN in the segment: RCV.FIN is the old row's through the ACK check, the pre-text
    -- stages and the text stage.
    have hrfin' : c'.recv.fin = false := by
      have e : c'.recv = c6.recv := by rw [hc']
      have e6 : c6.recv.fin = c5.recv.fin := by rw [shape6]
      have e5 : c5.recv = c2.recv := by rw [hc5s]
      rw [e, e6, e5, k2.2.2.2.2.2.2.2.2.2]; exact hrfin
    have old_reset : c.reset = conn.Reset.None :=
      old.live_no_reset (fun h => nomatch state.symm.trans h)
    refine ⟨hreply, (hst'.elim Or.inl
      (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h))))), hiss', hlt, ?_, ?_,
      fun h => ?_, fun h => ?_⟩
    · refine old.frame [.coldMask, .coldTx, .coldRx, .state, .reset, .closeReport, .sendFin,
          .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext, .recvEdge, .recvStorage,
          .recvLen, .ends, .tsOffset, .receiveShift, .scaling, .earlyLen, .offerTimestamps,
          .activeTsOffer, .stamps] ?_ ?_
      · row_same
        case r2Syn => rw [k'.2.2.2.1, k2.2.1]
        case nextRttConfig => rw [k'.2.2.2.2.1, k2.2.2.1]
      · row_rest
        case coldMaskSound => exact cold
        case liveNoReset => intro _; rw [k'.2.1, k2.1]; exact old_reset
        case liveNoCloseReport =>
          intro _; rw [hclose', h2.2.2.2]
          exact old.live_no_close_report (fun h => nomatch state.symm.trans h)
        case estFinNone =>
          -- ESTABLISHED only from an opened ESTABLISHED row, which has no FIN queued
          intro h
          rw [k'.2.2.1, h2.2.2.1]
          exact TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_established_fin_none c w mw wl1 ack cm
            (h2.2.1 (k'.1.symm.trans h))
        case closedFinNone =>
          intro h; rcases hst' with h' | h' | h' <;> rw [h'] at h <;> cases h
        case issLt =>
          rw [hiss']; exact old.iss_lt
        case estRecvFin => exact fun _ => hrfin'
        case rxShiftEq => rw [hbuf']; exact old.rx_shift_eq
        case synUnaIssSync =>
          -- SND.UNA is past ISS
          intro _
          refine ⟨fun h => ?_, fun h => ?_⟩
          · exfalso
            rcases hst' with h' | h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
          · exfalso
            have hv := congrArg UScalar.val h
            rw [hiss', ← unaIss] at hv
            omega
        case tsOffsetSync =>
          have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by
            rw [k'.2.2.2.2.2.1]; exact k2.2.2.2.1
          have eends : c'.ends = c.ends := k'.2.2.2.2.2.2.1.trans k2.2.2.2.2.1
          have eagr : c'.agreed =
              { c.agreed with ecn := (TcpLayerOldSyn.agreedAfter sg c.agreed).ecn } := by
            rw [k'.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.1]; exact TcpLayerOldSyn.agreedAfter_ecn sg c.agreed
          exact old.ts_offset_sync.of_stamps (fun _ => connected)
            (by rcases hst' with h | h | h <;> rw [h] <;> nofun) eends ets (by rw [eagr])
        case receiveShiftSync =>
          intro _
          have old_rs := old.receive_shift_sync connected
          have eagr : c'.agreed =
              { c.agreed with ecn := (TcpLayerOldSyn.agreedAfter sg c.agreed).ecn } := by
            rw [k'.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.1]; exact TcpLayerOldSyn.agreedAfter_ecn sg c.agreed
          rw [eagr]
          revert old_rs
          rw [hst]
          rcases hst' with h | h | h <;> rw [h] <;> cases c.agreed.scaling <;> exact id
        case preSyncClean =>
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exfalso <;>
            rcases hst' with h' | h' | h' <;> rw [h'] at h <;> cases h
        case sendMaxLeBuf => exact sendMax
    · rw [k'.2.2.2.2.2.2.2.2, k2.2.2.2.2.2.2.1]; exact old_cfg
    · exfalso
      rcases hst' with h' | h' | h' <;> rw [h'] at h <;> cases h
    · exfalso
      apply h
      rw [k'.2.1, k2.1]; exact old_reset

#print axioms synRecv_go_row_clauses

end TcpLayerTopHandshakeSynRecvGoRow
