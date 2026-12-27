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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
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

theorem bool_split {P : Prop} {b : Bool} (hT : b = true → P) (hF : b = false → P) : P := by
  cases b
  · exact hF rfl
  · exact hT rfl

/-- **The row the ACK check leaves** (`arrive_ack_with` on the SYN-RECEIVED
row, `TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage` then
`accept_ack` on `synAckedRow`): ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 (FIN-WAIT-2
only when the ACK covers a FIN we sent), ESTABLISHED only with no FIN queued,
SND.UNA past the old one, and the old row's FIN, reports, reset, R2, timestamp
offset, ends, agreement, RTT settings, ISS and receive side. -/
theorem synRecv_go_ack_row {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
    (c2.state = .Established → c2.send.fin = .None) ∧
    (c2.state = .FinWait2 → c.send.fin ≠ .None ∧ c.send.fin ≠ .Queued) ∧
    c2.send.fin = c.send.fin ∧ c2.reports = c.reports ∧ c2.reset = c.reset ∧
    (c2.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c2.next_rtt_config = c.next_rtt_config) ∧
    c2.send_cold.ts_offset = c.send_cold.ts_offset ∧ c2.ends = c.ends ∧ c2.agreed = c.agreed ∧
    c2.rtt_config = c.rtt_config ∧ c2.send.iss = c.send.iss ∧
    c.send.una.val < c2.send.una.val ∧ c2.recv = c.recv ∧ ColdMaskSound c2 := by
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
      mask sendRing (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have hcms2 : ColdMaskSound next' := core.1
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
  have afterAck := inRangeFacts.fin_transition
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
      obtain ⟨-, hs, -, hrep, hfin2, -⟩ := afterAck.1 done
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
      · obtain ⟨-, hs, -, hrep, hfin2, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        exact ⟨by rw [hs]; exact Or.inl established, fun _ => established, fun _ => sent, hfin2, hrep⟩
      · obtain ⟨-, hs, -, -, hrep, hfin2, -⟩ := (afterAck.2 done).1 waiting
        refine ⟨by rw [hs]; exact Or.inr (Or.inr rfl), fun hE => ?_, fun _ => sent, hfin2, hrep⟩
        rw [hs] at hE; cases hE
  refine ⟨h2.1, fun hE => ?_, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, ?_⟩
  · rw [h2.2.2.2.1]
    exact TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_established_fin_none c w mw wl1 ack cm
      (h2.2.1 hE)
  · rw [sameNext]
    refine ⟨hreset2, ⟨hr2s2, inRangeFacts.next_rtt_config_kept⟩, htso2, hends2, hagr2, hcfg2, hiss2, ?_, hrecv2, hcms2⟩
    rw [huna2]
    simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
    exact advancing

#print axioms synRecv_go_ack_row

open TcpLayerTopCloseArriveFinTake (FinTailKeep) in
/-- **The receive tail of the processed SYN-RECEIVED row, with or without
<FIN>** (`TcpLayerTopHandshakeSynRecvGoTail.past_tail` without FIN,
`past_tail_fin` and `fin_tail_row` with it): the steps before the text
stage (`p` before an old SYN,ACK settles ECN), the text stage of the segment past its SYN
(`TcpLayerOldSyn.textSeg`) from `c5` to `c6` keeping `FinTailKeep` and the receive
ring's size, the state kept with no peer FIN taken, or, on a FIN taken in
order, CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1 (our FIN not
sent, `ownFin`), and the final `owes` step. -/
theorem synRecv_go_tail_out {M B E Rw Ow : Type}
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    reply = .None ∧
    ∃ (c3 c4 p c5 c6 : conn.Conn B E),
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
            ok p) ∧
      ((rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off) →
        p = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      TcpEffect.GoSynAckEcn mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst p sg (Flags.ofNat sg.flags.val).syn c5 ∧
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
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 (TcpLayerOldSyn.textSeg sg) bytes = ok c6 ∧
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
       (rxInWin c seg = false ∧ TcpLayerGoReply.AnsweredOutside c seg c6 c')) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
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
    obtain ⟨hreply, c3, c4, p, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin,
      -, run6, run0, post0, -, hcase, hfinal⟩ :=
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
    refine ⟨hreply, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin, keep,
      by rw [hlen6, h5buf], ?_, run6, ackT, hfinal⟩
    rcases hst6 with ⟨e, f⟩ | ⟨h, f⟩
    · exact Or.inl ⟨e, by rw [f, h5recv]; exact hrfin⟩
    · exact Or.inr ⟨hfin, h, f⟩
  · obtain ⟨hreply, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin,
      hc6, post, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst past hack hfin hverd hrfin hnoKept hbytes hgo hrun h2st h2recv
    have kp := TcpLayerTopCloseArriveFinTake.finTakeKeep_of_post _ _ _ _ (bufLaw laws)
      (runsLaw laws) post
    have post' := post
    dsimp only [ArriveTextOpenPost] at post'
    obtain ⟨shape6, -, -, -, -, -, -, take⟩ := post'
    have hlen6 := take.storage
    have hn6 := take.next_lower
    have hle6 := take.next_upper
    have hblen6 := take.length
    dsimp only at hlen6 hn6 hle6 hblen6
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
    have hfinF : (TcpProtoSpec.Flags.ofNat (TcpLayerOldSyn.textSeg sg).flags.val).fin = false := by
      rw [TcpLayerOldSyn.textSeg_flags, ← hseg.flags]; exact hfin
    have arm := fun (hU : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val) =>
      TcpLayerTopDataGeneralGo.arrive_text_arm_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        h5open (Or.inl noKept5) hfinF hU hc6 h6open
    have unack := TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      h5open noKept5 hfinF hc6 h6open
    refine ⟨hreply, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin, keep,
      by rw [hlen6, h5buf], Or.inl ⟨e6.1, by rw [e6.2.1, h5recv]; exact hrfin⟩, hc6,
      ⟨hn6, room6, unack, fun hU => (arm hU).2.2.2.2.1, fun hU => ⟨(arm hU).2.2.1, ?_⟩⟩, hfinal⟩
    by_cases ho : c6.ack_owed = true
    · exact Or.inl ho
    · exact Or.inr ⟨(arm hU).2.2.2.1, fun hn => ((arm hU).2.2.2.2.2 hn).resolve_left ho⟩

#print axioms synRecv_go_tail_out

end TcpLayerTopHandshakeSynRecvGoRow
