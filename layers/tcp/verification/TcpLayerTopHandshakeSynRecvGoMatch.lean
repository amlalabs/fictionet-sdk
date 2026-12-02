import TcpLayerTopHandshakeSynRecvGoFields
import TcpLayerTopCloseArriveTextSpecOpenFrame
import TcpLayerTopCloseArriveClosingGoMatch
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopHandshakeSynRecvGoTimers
import TcpLayerTopHandshakeSynSentEstFields
import TcpLayerTopDataProcSnd
import TcpLayerTopDataProcBurstObsCwndReduced
import TcpLayerTopTimersTickEcnRfc
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataGeneralGoTextZero
import TcpLayerTopDataGeneralGoTextFin
import TcpLayerTopCloseArriveTextSpecOpenTotal

/-! # The match of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoMatch`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing with
the variables below set to: SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2 <-
SEG.ACK". The native run: `arrive_ack_with` on the SYN-RECEIVED row is
`accept_ack` on the row `synAckedRow` makes, which already holds SEG.WND,
SEG.SEQ and SEG.ACK as SND.WND, SND.WL1 and SND.WL2
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`); the
receive tail keeps the send side (`TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send`).

* `synRecv_go_ack_send`: the send side of the ACK stage's row `c2`: SND.UNA
  is the lifted SEG.ACK, past SND.UNA and at most SND.MAX; ISS and SND.MAX
  kept; SND.WND, SND.WL1 and SND.WL2 the segment's (the `take_window` that
  `accept_ack` runs on `synAckedRow` finds the window already taken from this
  segment and leaves it); SND.MAX.WND the larger of the old one and SEG.WND;
  the send buffer less the text the ACK covers (`advance_una_inner`); the
  clock, the agreement and the timestamp fields kept.
* `synRecv_go_snd_sync`: `RowMatchesInc.snd_sync` of the processed row
  against the record's new last log, by
  `TcpLayerTopCloseArriveClosingGoMatch.snd_sync_syn_acked`.
-/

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

namespace TcpLayerTopHandshakeSynRecvGoMatch

/-! ## The send side of the ACK stage -/

/-- **The send side of the ACK stage of a SYN-RECEIVED row** (see the module
comment). -/
theorem synRecv_go_ack_send {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack pos : U64,
      seq.lift_seq c.send.una sg.ack = ok ack ∧ seq.lift_seq c.recv.next sg.seq = ok pos ∧
      c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      c2.send.iss = c.send.iss ∧ c2.send.una = ack ∧ c2.send.max = c.send.max ∧
      c2.send.max_window.val =
        max c.send.max_window.val (sg.window.val * 2 ^ c.agreed.send_shift.val) ∧
      c2.send.window.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
      c2.send.wl1 = pos ∧ c2.send.wl2 = ack ∧ c2.recv_cold = c.recv_cold ∧ c2.recv = c.recv ∧
      c2.send_buffer.len.val = c.send_buffer.len.val -
        (min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1)) ∧
      (∀ k, k < c2.send_buffer.len.val →
        ringByteAt (bufLaw laws) c2.send_buffer k = ringByteAt (bufLaw laws) c.send_buffer
          ((min ack.val (match c.send.fin with
            | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
      c2.now = c.now ∧ c2.agreed = c.agreed ∧ c2.ts_recent = c.ts_recent ∧
      c2.last_ack_sent = c.last_ack_sent ∧
      c2.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      c2.send_cold.ts_bytes = c.send_cold.ts_bytes := by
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
  obtain ⟨ack, hlift, hout, hle, hadv⟩ :=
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
  obtain ⟨w, mw, wl1, cm, hw, hmw, hwl1, -, mask, hacc⟩ := hadv hin1 hin2 advancing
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
  obtain ⟨step', next', run', core, -, -, window, -⟩ :=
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
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, hmw2, hrecv2, hnow2, -, hagr2, -, -, -, -, hrec2,
    hlas2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc2, -, -, -, -, -, -, -, -, -, htsat2, htsb2, -⟩ := core
  -- `take_window` on the opened row: its SND.WL1 and SND.WL2 already name this segment.
  obtain ⟨pos, hpos, hT, hF⟩ := window.1 (Nat.le_of_lt advancing)
  have hpw : pos = wl1 := by
    have h : seq.lift_seq c.recv.next sg.seq = ok pos := hpos
    rw [hwl1] at h
    exact (TcpLayerArrive.ok_inj h).symm
  rw [hpw] at hT hF
  have hwin : next'.send.window.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
      next'.send.wl1 = wl1 ∧ next'.send.wl2 = ack := by
    rcases Bool.eq_false_or_eq_true
        (TcpProtoSpec.lt32 (UInt32.ofNat opened.send.wl1.val) (UInt32.ofNat wl1.val) ||
          (decide (UInt32.ofNat opened.send.wl1.val = UInt32.ofNat wl1.val) &&
            TcpProtoSpec.le32 (UInt32.ofNat opened.send.wl2.val) (UInt32.ofNat ack.val))) with
      h | h
    · exact hT h
    · obtain ⟨h1, h2, h3⟩ := hF h
      have same : opened.send.wl1 = wl1 ∧ opened.send.wl2 = ack := ⟨rfl, rfl⟩
      rw [ite_eq_left same] at h1
      exact ⟨h1.trans hw, h2, h3⟩
  rw [sameNext]
  refine ⟨ack, wl1, hlift, hwl1, advancing, hin2, hin1, hiss2, ?_, hmax2, ?_, hwin.1, hwin.2.1,
    hwin.2.2, hrc2, hrecv2, (window.2.2.1 advancing).1, (window.2.2.1 advancing).2, hnow2, hagr2,
    hrec2, hlas2, htsat2, htsb2⟩
  · rw [huna2]
    simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
  · rw [hmw2]
    change max mw.val (sg.window.val * 2 ^ c.agreed.send_shift.val) = _
    rw [hmw, hw, Nat.max_assoc, Nat.max_self]

#print axioms synRecv_go_ack_send


/-! ## What the processed row keeps -/

section Keep

variable {B E : Type}

/-- The parts of the processed SYN-RECEIVED row that are the old row's, its
state, its send sequence numbers, and the ACK window the ACK stage records. -/
structure SynRecvGoKeep (c c' : conn.Conn B E) (sg : arrive.Seg) (hasFin : Bool) : Prop where
  state : (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) ∨
    (hasFin = true ∧ (c'.state = .CloseWait ∨ c'.state = .Closing))
  recv_fin : c'.recv.fin = true ↔ c'.state = .CloseWait ∨ c'.state = .Closing
  /-- FIN-WAIT-1, FIN-WAIT-2 and CLOSING follow a CLOSE that queued our FIN. -/
  fin_of_close : c'.state ≠ .Established → c'.state ≠ .CloseWait → c.send.fin ≠ .None
  /-- FIN-WAIT-2 only when the ACK covers a FIN we sent. -/
  fw2_sent : c'.state = .FinWait2 → ∃ at' : U64, c.send.fin = .Sent at'
  /-- CLOSE-WAIT only from ESTABLISHED, which holds no FIN of ours. -/
  cw_none : c'.state = .CloseWait → c.send.fin = .None
  iss : c'.send.iss = c.send.iss
  max : c'.send.max = c.send.max
  una_gt : c.send.una.val < c'.send.una.val
  una_le : c'.send.una.val ≤ c'.send.max.val
  fin : c'.send.fin = c.send.fin
  isn : c'.incarnation.isn = c.incarnation.isn
  now : c'.now = c.now
  ends : c'.ends = c.ends
  agreed : c'.agreed = c.agreed
  nagle : c'.nagle = c.nagle
  idle : c'.idle = c.idle
  opened : c'.opened = c.opened
  keep_alive_ms : c'.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = c.user_timeout_ms
  generation : c'.generation = c.generation
  tos : c'.tos = c.tos
  hop_limit : c'.hop_limit = c.hop_limit
  settings : c'.settings = c.settings
  has_rx_ack_window : c'.has_rx_ack_window = true
  last_rx_ack_window : c'.last_rx_ack_window = sg.window
  /-- No negative-advice reply is raised or cleared by the ACK. -/
  negative_advice_owed : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  repair : c'.congestion.repair = c.congestion.repair
  /-- The probe mark is kept (`accept_ack` and the receive tail do not touch it). -/
  probe_seen : c'.retrans.probe_seen = c.retrans.probe_seen
  /-- The recorded persist probe is kept (`arrive_ack_with_go_probe_at`; the receive tail does
  not touch it). -/
  probe_at : c'.retrans.probe_at = c.retrans.probe_at
  /-- A peer FIN taken owes its ACK (`arrive_text_open_frame`). -/
  fin_ack : c'.recv.fin = true → c'.ack_owed = true

theorem SynRecvGoKeep.open_state {c c' : conn.Conn B E} {sg : arrive.Seg}
    (k : SynRecvGoKeep c c' sg false) :
    c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 :=
  k.state.resolve_right (fun h => Bool.noConfusion h.1)

theorem SynRecvGoKeep.closed_fin {c c' : conn.Conn B E} {sg : arrive.Seg}
    (k : SynRecvGoKeep c c' sg false) (hne : c'.state ≠ .Established) :
    c.send.fin ≠ .None := by
  apply k.fin_of_close hne
  rcases k.open_state with h | h | h <;> rw [h] <;> intro h <;> cases h

/-- The states the processed SYN-RECEIVED row can be in, with or without <FIN>:
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 (`SynRecvGoKeep.state`), or, after a taken
peer FIN, CLOSE-WAIT or CLOSING. -/
theorem SynRecvGoKeep.live_state {c c' : conn.Conn B E} {sg : arrive.Seg} {b : Bool}
    (k : SynRecvGoKeep c c' sg b) :
    c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing := by
  rcases k.state with (h | h | h) | ⟨-, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **What the processed SYN-RECEIVED row keeps** (`SynRecvGoKeep`). The
receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_keep {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    SynRecvGoKeep c c' sg seg.header.flags.fin := by
  obtain ⟨ack, hsend, hstFin, -, hgen', hiss', hmax', huna', hadv, hle, ⟨h2, cms2⟩, recvFinFree, finTransition, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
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
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack0, -, hout, hle0, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack0.val := by
    by_contra h
    have := hout (Or.inl (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack0.val ≤ c.incarnation.send.max.val := by
    by_contra h
    have := hout (Or.inr (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have advancing : c.incarnation.send.una.val < ack0.val := by
    by_contra h
    have := hle0 hin1 hin2 (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv0 hin1 hin2 advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack0 cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack0 cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack0.val ∧
      ack0.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, _, _, _, ackRepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  subst sameNext
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, hagr2, -, -, hnagle2,
    hidle2, -, -, -, -, hopened2, hisn2, -, -, -, hkam2, hutm2, -, -, -, hgen2, htos2, hhop2, -, -, -,
    -, hset2, -, -, hps2, hnao2, -, -, -, -, -, -, -, hhas2, hlast2, afterAck⟩ := core
  dsimp only at afterAck
  -- The ACK stage keeps our FIN, and leaves FIN-WAIT-2 only from FIN-WAIT-1.
  have hfin2 : c2.send.fin = c.send.fin ∧
      (c2.state ≠ .Established → opened.state = .FinWait1) ∧
      (c2.state = .FinWait2 → ∃ at' : U64, c.send.fin = .Sent at') := by
    rcases Bool.eq_false_or_eq_true (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val else opened.send.una.val) > at'.val)
        | _ => false) with done | done
    · have sent : ∃ at' : U64, c.send.fin = .Sent at' := by
        revert done
        change (match c.incarnation.send.fin with
          | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val
              else opened.send.una.val) > at'.val)
          | _ => false) = true → _
        cases c.incarnation.send.fin with
        | Sent at' => exact fun _ => ⟨at', rfl⟩
        | None => intro h; cases h
        | Queued => intro h; cases h
      rcases openedState with e | f
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).2.2.2 (by rw [e]; nofun) (by rw [e]; nofun)
          (by rw [e]; nofun)
        obtain ⟨-, -, -, -, -, hf, -⟩ := (afterAck.2 done).2.2.2 (by rw [e]; nofun)
          (by rw [e]; nofun) (by rw [e]; nofun)
        exact ⟨hf, fun hne => absurd (hs.trans e) hne, fun _ => sent⟩
      · obtain ⟨-, -, -, -, -, -, hf, -⟩ := (afterAck.2 done).1 f
        exact ⟨hf, fun _ => f, fun _ => sent⟩
    · obtain ⟨-, hs, -, -, -, hf, -⟩ := afterAck.1 done
      refine ⟨hf, fun hne => ?_, fun h2 => ?_⟩
      · rcases openedState with e | f
        · exact absurd (hs.trans e) hne
        · exact f
      · rcases openedState with e | f
        · rw [hs, e] at h2; cases h2
        · rw [hs, f] at h2; cases h2
  -- The receive tail.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, -,
    h5text, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 hrecv2
      (fun _ => cms2)
  have hfinAck : c'.recv.fin = true → c'.ack_owed = true := by
    obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
    have step := TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws)
      (by rw [h5st]; exact h2) (h5sound cms2) (by rw [h5buf]; exact recvRing)
      (by rw [h5early, h5recv, h5buf]; exact hruns) (by rw [h5recv]; exact nxtEdge)
      (by rw [h5recv]; exact edge) hbytes h5text
    intro hf
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received] at hf ⊢
      rcases step.fin with ⟨-, r6⟩ | ⟨-, o6, -⟩
      · change c6.recv.fin = true at hf
        rw [r6, h5recv, hrfin] at hf
        cases hf
      · exact o6
    · rw [outside]
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame
  have k : c'.now = c2.now ∧ c'.ends = c2.ends ∧ c'.agreed = c2.agreed ∧ c'.nagle = c2.nagle ∧
      c'.idle = c2.idle ∧ c'.opened = c2.opened ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
      c'.user_timeout_ms = c2.user_timeout_ms ∧ c'.tos = c2.tos ∧ c'.hop_limit = c2.hop_limit ∧
      c'.settings = c2.settings ∧ c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window := by
    rw [hc', frame, hc5s]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨kNow, kEnds, kAgr, kNagle, kIdle, kOpened, kKam, kUtm, kTos, kHop, kSet, kHas, kLast⟩ := k
  have kNao : c'.retrans.negative_advice_owed = c2.retrans.negative_advice_owed := by
    rw [hc', frame, hc5s]
  have transitions : (c'.state = c2.state ∧ c'.recv.fin = false) ∨
      (seg.header.flags.fin = true ∧
        ((c2.state = .Established ∧ c'.state = .CloseWait) ∨
          (c2.state = .FinWait1 ∧ c'.state = .Closing)) ∧ c'.recv.fin = true) := by
    cases hf : seg.header.flags.fin
    · exact Or.inl ⟨hstFin hf, (recvFinFree hf).trans hrfin⟩
    · have unsent := ownFin hf
      have notWait2 : c2.state ≠ .FinWait2 := by
        intro wait
        obtain ⟨at', sent⟩ := hfin2.2.2 wait
        rw [sent] at unsent
        rcases unsent with h | h <;> cases h
      rcases finTransition notWait2 (by rw [hsend, hfin2.1]; exact unsent) with stayed | taken
      · exact Or.inl ⟨stayed.1, stayed.2.trans hrfin⟩
      · exact Or.inr ⟨rfl, taken⟩
  have hclosed2 : c2.state ≠ .Established → c.send.fin ≠ .None := by
    intro hne hnone
    have hf : opened.state = .FinWait1 := hfin2.2.1 hne
    change (if TcpLayerTopHandshakeSynRecvClassifyAck.finNone c.incarnation.send.fin then
      conn.State.Established else .FinWait1) = .FinWait1 at hf
    have hn : c.incarnation.send.fin = .None := hnone
    rw [hn] at hf
    simp [TcpLayerTopHandshakeSynRecvClassifyAck.finNone] at hf
  have hclosed : c'.state ≠ .Established → c'.state ≠ .CloseWait → c.send.fin ≠ .None := by
    intro hne notCloseWait
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · apply hclosed2
      rw [← stayed.1]
      exact hne
    · exact absurd closeWait.2 notCloseWait
    · exact hclosed2 (by rw [closing.1]; nofun)
  have hstate : (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) ∨
      (seg.header.flags.fin = true ∧ (c'.state = .CloseWait ∨ c'.state = .Closing)) := by
    rcases transitions with stayed | ⟨flag, closeWait | closing, _⟩
    · exact Or.inl (by rw [stayed.1]; exact h2)
    · exact Or.inr ⟨flag, Or.inl closeWait.2⟩
    · exact Or.inr ⟨flag, Or.inr closing.2⟩
  have hwait2 (h : c'.state = .FinWait2) : ∃ at' : U64, c.send.fin = .Sent at' := by
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · exact hfin2.2.2 (stayed.1.symm.trans h)
    · rw [closeWait.2] at h; cases h
    · rw [closing.2] at h; cases h
  have recvFin : c'.recv.fin = true ↔ c'.state = .CloseWait ∨ c'.state = .Closing := by
    rcases transitions with stayed | ⟨_, taken, received⟩
    · rw [stayed.1, stayed.2]
      constructor
      · intro h; cases h
      · rcases h2 with state | state | state <;> rw [state] <;> intro h <;>
          rcases h with h | h <;> cases h
    · exact ⟨fun _ => taken.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2),
        fun _ => received⟩
  have hcw : c'.state = .CloseWait → c.send.fin = .None := by
    intro hcw
    obtain ⟨-, hest2, -, hfeq, -⟩ := TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · rw [stayed.1] at hcw
      rcases h2 with h | h | h <;> rw [h] at hcw <;> cases hcw
    · rw [← hfeq]; exact hest2 closeWait.1
    · rw [closing.2] at hcw; cases hcw
  exact
    { state := hstate
      recv_fin := recvFin
      fin_of_close := hclosed
      fw2_sent := hwait2
      cw_none := hcw
      iss := hiss', max := hmax', una_gt := by rw [huna']; exact hadv
      una_le := by rw [huna', hmax']; exact hle
      fin := by rw [hsend]; exact hfin2.1
      isn := by
        rw [show c'.incarnation.isn = c2.incarnation.isn by rw [hc', frame, hc5s]]
        exact hisn2
      now := kNow.trans hnow2, ends := kEnds.trans hends2, agreed := kAgr.trans hagr2
      nagle := kNagle.trans hnagle2, idle := kIdle.trans hidle2
      opened := kOpened.trans hopened2, keep_alive_ms := kKam.trans hkam2
      user_timeout_ms := kUtm.trans hutm2
      generation := hgen'
      tos := kTos.trans htos2, hop_limit := kHop.trans hhop2, settings := kSet.trans hset2
      has_rx_ack_window := kHas.trans hhas2, last_rx_ack_window := kLast.trans hlast2
      negative_advice_owed := kNao.trans hnao2
      repair := by rw [hc', frame, hc5s]; exact ackRepair
      probe_seen := by rw [hc', frame, hc5s]; exact hps2
      probe_at := by
        rw [hc', frame, hc5s]
        exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
      fin_ack := hfinAck }

#print axioms synRecv_go_keep

end Keep

/-! ## `snd_sync` -/

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed SYN-RECEIVED row** against the record's new
last log (the arrival and its reaction): the log's send state sets the
acknowledged-SYN latch and takes SND.WND, SND.WL1 and SND.WL2 from the
segment (RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE), as the row does
(`synRecv_go_ack_send`). The receive premises are `open_tail_shape`'s;
`hshift` is the send shift the log has settled. -/
theorem synRecv_go_snd_sync {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (unaIss : c.send.una = c.send.iss)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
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
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, hsend, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, pos, hlift, hpos, hadv, hin2, hin1, h2iss, h2una, h2max, h2mw, h2w, h2wl1, h2wl2, -, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, maxWin, _, _, _, _,
    nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by omega
  have hU2 : c.send.una.val < 2 ^ 62 := by omega
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hR2 : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  rw [hpos] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq _ _ hlo hseq, Nat.mod_eq_of_lt hseq]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val unaIss
    omega
  rw [hackv] at hin1 hin2 hadv
  exact TcpLayerTopCloseArriveClosingGoMatch.snd_sync_syn_acked (aw := sg.ack.val)
    (wv := sg.window.val) hm hft hes hiss_max unaIss hU (unaNxt.trans nxtMax) (span_of_room span) maxWin hshift
    hact (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hseg.ack)
    haw hxwin hin1 hin2 hadv (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
    (by rw [hsend, h2una]; exact hackv) (by rw [hsend]; exact h2mw)
    ⟨by rw [hsend]; exact h2w, by rw [hsend, h2wl1]; exact hpos32,
      by rw [hsend, h2wl2]; exact hackv⟩

#print axioms synRecv_go_snd_sync

/-! ## The log-observer fields -/

section Log

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoLog (procInc_entries go_log)


/-- After the arrival the log is established: the ACK set the acknowledged-SYN
latch (`hsnd'`, the processed row's `snd_sync`). -/
theorem synRecv_go_established {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hsynx : x.seg.header.flags.syn = false)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds lwB lwE l nm c' (procInc inc (Entry.received x m :: es))) :
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hiu : c.send.iss.val = c.send.una.val := (congrArg UScalar.val hui).symm
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss
    exact ⟨by omega, k.una_le⟩
  have hws := cwndOnly_proj hes
  have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h := (hsnd' hft' (Nat.lt_of_lt_of_le hacked.1 hacked.2)).2.2.2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h.trans (decide_eq_true hacked.1)
  unfold established
  rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsynx).1,
    TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph, hsa']
  rfl

#print axioms synRecv_go_established

/-- **`no_pending_obl` of the processed SYN-RECEIVED row**, from the step's
endpoint trace: no endpoint obligation is pending after the arrival and its
reactions (`TcpLayerTopHandshakeSynRecvGoStep.go_trace_synRecv`, second
conjunct, with the reactions of `ReactionStep`). -/
theorem synRecv_go_no_pending_obl {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (h : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened) :
    Fld.no_pending_obl.holds lwB lwE l nm row (procInc inc (Entry.received x m :: es)) := by
  dsimp only [Fld.holds]
  rw [procInc_entries]
  exact h

#print axioms synRecv_go_no_pending_obl

/-- The fields of `RowMatchesInc` of the processed SYN-RECEIVED row that
`synRecv_go_log_fields` proves. -/
structure SynRecvGoLogFields (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  in_names : Fld.in_names.holds lwB lwE l nm row inc
  pair_eq : Fld.pair_eq.holds lwB lwE l nm row inc
  receive_mss_ok : Fld.receive_mss_ok.holds lwB lwE l nm row inc
  sent_le_now : Fld.sent_le_now.holds lwB lwE l nm row inc
  fin_sent_iff : Fld.fin_sent_iff.holds lwB lwE l nm row inc
  no_abort_call : Fld.no_abort_call.holds lwB lwE l nm row inc
  fin_called_iff : Fld.fin_called_iff.holds lwB lwE l nm row inc
  settings_sync : Fld.settings_sync.holds lwB lwE l nm row inc
  path_room : Fld.path_room.holds lwB lwE l nm row inc
  our_syns_ws : Fld.our_syns_ws.holds lwB lwE l nm row inc
  syn_unacked_syn_acks : Fld.syn_unacked_syn_acks.holds lwB lwE l nm row inc
  not_ended : Fld.not_ended.holds lwB lwE l nm row inc
  not_awaiting_rst : Fld.not_awaiting_rst.holds lwB lwE l nm row inc
  not_pending_abort : Fld.not_pending_abort.holds lwB lwE l nm row inc
  no_owed_rst : Fld.no_owed_rst.holds lwB lwE l nm row inc
  listening_eq : Fld.listening_eq.holds lwB lwE l nm row inc
  phase_eq : Fld.phase_eq.holds lwB lwE l nm row inc
  live_sync : Fld.live_sync.holds lwB lwE l nm row inc
  state_sync : Fld.state_sync.holds lwB lwE l nm row inc
  agreed_scaling_sync : Fld.agreed_scaling_sync.holds lwB lwE l nm row inc
  agreed_sack_sync : Fld.agreed_sack_sync.holds lwB lwE l nm row inc
  repair_sack_sync : Fld.repair_sack_sync.holds lwB lwE l nm row inc
  agreed_sync : Fld.agreed_sync.holds lwB lwE l nm row inc
  rx_ack_window_sync : Fld.rx_ack_window_sync.holds lwB lwE l nm row inc
  fin_in_closing : Fld.fin_in_closing.holds lwB lwE l nm row inc
  listen_sync : Fld.listen_sync.holds lwB lwE l nm row inc
  syn_sent_syns : Fld.syn_sent_syns.holds lwB lwE l nm row inc
  syn_recv_passive : Fld.syn_recv_passive.holds lwB lwE l nm row inc
  syn_recv_reopened : Fld.syn_recv_reopened.holds lwB lwE l nm row inc
  syn_recv_not_resumed : Fld.syn_recv_not_resumed.holds lwB lwE l nm row inc
  syn_recv_listen_carried : Fld.syn_recv_listen_carried.holds lwB lwE l nm row inc
  unsent_syn_no_syns : Fld.unsent_syn_no_syns.holds lwB lwE l nm row inc
  syn_unacked_no_text : Fld.syn_unacked_no_text.holds lwB lwE l nm row inc
  syn_unacked_fin_sent : Fld.syn_unacked_fin_sent.holds lwB lwE l nm row inc
  syn_ack_peer_sync : Fld.syn_ack_peer_sync.holds lwB lwE l nm row inc
  ecn_setup_syn_ack : Fld.ecn_setup_syn_ack.holds lwB lwE l nm row inc
  syn_probe_unanswered : Fld.syn_probe_unanswered.holds lwB lwE l nm row inc
  tw_una_max : Fld.tw_una_max.holds lwB lwE l nm row inc
  tw_retransmit_clear : Fld.tw_retransmit_clear.holds lwB lwE l nm row inc
  crossing_offers : Fld.crossing_offers.holds lwB lwE l nm row inc
  syn_ack_ts_stamps : Fld.syn_ack_ts_stamps.holds lwB lwE l nm row inc
  syn_sent_edge : Fld.syn_sent_edge.holds lwB lwE l nm row inc
  syn_ack_ts_offer : Fld.syn_ack_ts_offer.holds lwB lwE l nm row inc

/-- **The log-observer fields of the processed SYN-RECEIVED row**
(`SynRecvGoLogFields`) against the record's new last log, for any call log
`l ++ r`. The log leaves SYN-RECEIVED for the synchronized phase: the ACK
sets the acknowledged-SYN latch (`hsnd'`, the processed row's `snd_sync`,
`synRecv_go_snd_sync`). `hph`, `hui` and `hfin0` are the old row's
`SynRecvEnv.phase`, `una_iss` and `fin`. -/
theorem synRecv_go_log_fields {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hrfin : c.recv.fin = false)
    (hact : x.d.action = .process)
    (hacc : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hsynx : x.seg.header.flags.syn = false)
    (hackx : x.seg.header.flags.ack = true)
    (hwinx : x.seg.header.window = UInt16.ofNat sg.window.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hrcv' : Fld.rcv_sync.holds lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    SynRecvGoLogFields lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr' : c'.state ≠ .SynReceived := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  -- FIN-WAIT-2 needs a FIN we sent, which SYN-RECEIVED has not.
  have hnfw2 : c'.state ≠ .FinWait2 := by
    intro h
    obtain ⟨at', hs⟩ := k.fw2_sent h
    rcases hfin0 with h0 | h0 <;> rw [h0] at hs <;> cases hs
  set inc' := procInc inc (Entry.received x m :: es) with hinc'
  have hoff : ∀ f : Fld, f.offIn c'.state = true → f.holds lwB lwE (l ++ r) nm c' inc' :=
    fun f h => f.off_holds h
  have hiu : c.send.iss.val = c.send.una.val := (congrArg UScalar.val hui).symm
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss
    exact ⟨by omega, k.una_le⟩
  have hoffA : ∀ f : Fld, f.offAcked = true → f.holds lwB lwE (l ++ r) nm c' inc' :=
    fun f h => f.offAcked_holds h hacked
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] ++ es := by
    rw [hinc', procInc_entries]; simp
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨hps, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsynx
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, o_tw, o_cl, o_la, o_ofa⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hest1 : established inc.agreed (inc.proto ++ [.received x]) = true :=
    synRecv_go_established k hph hui hsynx hes hsnd'
  have hph1 : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    unfold phase; simp [hest1]
  have hended1 : ended (inc.proto ++ [.received x]) = false := by
    have h0 := hm.not_ended
    unfold ended at h0 ⊢
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [h0, hact]
  have hawaiting1 : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp [hact]
  -- The replies owed after the arrival: the old ones settled, and for a segment outside the
  -- window (the zero-window allowance) the ACK it demands (RFC 9293 section 3.8.6.1).
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ∨
      owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ++
        [TcpProtoSpec.Reply.ack x.d.rcvNxt] := by
    have e : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
          (inc.proto, .received x) := by
      unfold owedReplies
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hacc with h0 | h0
    · left; simp [hact, hph, h0]
    · right; simp [hact, hph, h0]
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    go_log (row' := c') (es := Entry.received x m :: es) hm
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' k.nagle (by rw [k.settings]) (by rw [k.settings]) k.user_timeout_ms
      k.keep_alive_ms (by rw [k.settings]) k.tos k.hop_limit k.opened (by rw [k.agreed]) k.fin
  -- The peer's FIN: none before; after, taken exactly when the row took it (`hrcv'`).
  obtain ⟨-, -, -, -, -, hpf, -⟩ := hm.rcv_sync hft hnss
  have hpf0 : peerFinSeq inc.agreed inc.proto = none := by
    rw [hrfin] at hpf
    cases h : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some v => rw [h] at hpf; cases hpf
  have hpf1' : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = c'.recv.fin := by
    obtain ⟨-, o_pfin, -⟩ :=
      TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) hws
    obtain ⟨-, -, -, -, -, h, -⟩ := hrcv' hft' hnss'
    rw [hagreed, hproto, o_pfin] at h
    exact h
  have hof0 : ourFinSeq inc.proto = none := (hm.fin_sent_iff hft).2 hfin0
  have hof1 : ourFinSeq (inc.proto ++ [.received x]) = none := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hof0]
  have hfa1' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    simp [ourFinAcked, hof1]
  obtain ⟨-, -, la0, -⟩ := hm.state_sync hft
  rw [hst] at la0
  refine
    { in_names := ?_, pair_eq := ?_, receive_mss_ok := fun _ => g_mss, sent_le_now := ?_,
      fin_sent_iff := ?_, no_abort_call := g_abort, fin_called_iff := fun _ => g_closecall,
      settings_sync := g_settings, path_room := ?_, our_syns_ws := ?_, not_ended := ?_,
      not_awaiting_rst := ?_, not_pending_abort := ?_, no_owed_rst := ?_, listening_eq := ?_,
      phase_eq := ?_, live_sync := ?_, state_sync := ?_, agreed_scaling_sync := ?_,
      agreed_sack_sync := fun _ _ _ => by
        rw [k.agreed, hproto,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hps, hours]
        exact hm.agreed_sack_sync hft hnss (by rw [hst]; intro h; cases h),
      repair_sack_sync := fun _ => by rw [k.repair, k.agreed]; exact hm.repair_sack_sync hft,
      agreed_sync := ?_, rx_ack_window_sync := ?_, fin_in_closing := ?_,
      listen_sync := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_sent_syns := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_passive := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_reopened := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_not_resumed := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_listen_carried := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      tw_una_max := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      tw_retransmit_clear := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      unsent_syn_no_syns := hoffA _ rfl, syn_unacked_fin_sent := hoffA _ rfl, syn_unacked_no_text := hoffA _ rfl,
      syn_unacked_syn_acks := hoffA _ rfl,
      syn_ack_ts_offer := hoffA _ rfl,
      syn_ack_peer_sync := hoffA _ rfl, ecn_setup_syn_ack := hoffA _ rfl,
      syn_probe_unanswered := hoffA _ rfl,
      syn_sent_edge := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_live hm hft hnss' (by rw [k.agreed])
        (by
          rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]),
      crossing_offers := ?_ }
  · change nm ∈ names (toHostLog (l ++ r))
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl hm.in_names
  · change HasFourTuple c'.state → endsToPair c'.ends = inc'.pair
    intro _
    rw [k.ends]
    exact hm.pair_eq hft
  · change ∀ t, c'.now.val ≤ t → bytesSent inc'.proto t = bytesSent inc'.proto c'.now.val
    intro t ht
    rw [hproto, o_bytes, o_bytes, k.now]
    exact hm.sent_le_now t (by rwa [k.now] at ht)
  · intro _
    rw [k.fin, hproto, o_fin]
    exact hm.fin_sent_iff hft
  · dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · exact hm.path_room e hn t n hmtu
      · rw [List.mem_singleton] at hn
        subst e
        rcases hmtu with hm' | hm' <;> cases hm'
    · obtain ⟨t', rfl⟩ := hws e hn
      rcases hmtu with hm' | hm' <;> cases hm'
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    exact hm.our_syns_ws
  · change ended inc'.proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]
    exact hended1
  · change awaitingRstClose inc'.proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]
    exact hawaiting1
  · change pendingAbort inc'.agreed inc'.proto = false
    rw [hproto, hagreed]
    exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
  · change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
    rcases howed1 with e | e
    · rw [e]
      exact fun o ho => hm.no_owed_rst o (mem_settleOwed_rst ho)
    · rw [e]
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hm.no_owed_rst o (mem_settleOwed_rst ho)
      · simp at ho
  · change listening (entries inc'.log) =
      (match c'.state with | .Listen => true | _ => false)
    have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsynx hm.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hm.listening_eq,
      hst]
    rcases k.live_state with h | h | h | h | h <;> rw [h]
  · change phase inc'.agreed inc'.proto = rowPhase c'
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
    unfold rowPhase
    rcases k.live_state with h | h | h | h | h <;> rw [h]
  · intro _
    refine ⟨?_, fun h => absurd h hnss'⟩
    change connectionLive inc.agreed (entries inc'.log) inc.start.isReopened = true
    have hph0 : phase inc.agreed (proj (entries inc.log)) = .synReceived := hph
    have hph1' : phase inc.agreed (proj (entries inc.log) ++ [.received x]) = .synchronized := hph1
    have hend0 : ended (proj (entries inc.log)) = false := hm.not_ended
    have hend1 : ended (proj (entries inc.log) ++ [.received x]) = false := hended1
    have hlive : connectionLive inc.agreed (entries inc.log ++ [Entry.received x m])
        inc.start.isReopened = connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
      unfold connectionLive
      have e1 : (Phase.synchronized != Phase.start) = (Phase.synReceived != Phase.start) := by
        decide
      rw [List.any_append, TcpLayerTopDataRfcRx.proj_snoc_received, hph0, hph1', hend0, hend1]
      simp [Entry.openCall, e1]
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes, hlive]
    exact (hm.live_sync hft).1
  · intro _
    change timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, hfa1']
    cases hrf : c'.recv.fin
    · -- The FIN not taken: the log's peer FIN stays none.
      have hpf1 : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none := by
        rw [hrf] at hpf1'
        cases h : peerFinSeq inc.agreed (inc.proto ++ [.received x]) with
        | none => rfl
        | some v => rw [h] at hpf1'; cases hpf1'
      obtain ⟨-, hla1, htw1, hcl1⟩ :=
        TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hsynx
          (hpf1.trans hpf0.symm)
      rw [htw1, hcl1, hla1, hfa1', hpf0, la0]
      rcases k.live_state with h | h | h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · exact absurd h hnfw2
      · exact absurd (k.recv_fin.mpr (Or.inl h)) (by rw [hrf]; exact Bool.false_ne_true)
      · exact absurd (k.recv_fin.mpr (Or.inr h)) (by rw [hrf]; exact Bool.false_ne_true)
    · -- The FIN taken: CLOSE-WAIT (no CLOSE before) or CLOSING (our FIN queued by a CLOSE).
      obtain ⟨fs, hfs⟩ : ∃ fs, peerFinSeq inc.agreed (inc.proto ++ [.received x]) = some fs := by
        rw [hrf] at hpf1'
        cases h : peerFinSeq inc.agreed (inc.proto ++ [.received x]) with
        | none => rw [h] at hpf1'; cases hpf1'
        | some v => exact ⟨v, rfl⟩
      rcases k.recv_fin.mp hrf with h | h
      · have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
          hm.no_close_requested_of_fin_none hft (k.cw_none h) hwire
        obtain ⟨tw1, cl1, la1, -⟩ :=
          TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x hof0 hncr
        rw [tw1, cl1, la1, h]
        simp
      · have hq : c.send.fin = .Queued := by
          have hne : c.send.fin ≠ .None :=
            k.fin_of_close (by rw [h]; intro h'; cases h') (by rw [h]; intro h'; cases h')
          rcases hfin0 with h0 | h0
          · exact absurd h0 hne
          · exact h0
        have hac : activeClose inc.agreed inc.proto = true := by
          have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
            (hm.fin_called_iff hft).mp (by rw [hq]; intro h'; cases h')
          obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
          cases e with
          | user t u =>
            cases u with
            | close =>
              have hmem_p : Event.closeRequested t ∈ inc.proto := by
                show Event.closeRequested t ∈ proj (entries inc.log)
                unfold proj; rw [List.mem_filterMap]
                exact ⟨.user t .close, he, rfl⟩
              exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed
                inc.proto hmem_p hpf0
            | _ => simp [Entry.closeCall] at hcc
          | _ => simp [Entry.closeCall] at hcc
        have hac' : activeClose inc.agreed (inc.proto ++ [.received x]) = true := by
          rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received]; exact hac
        rw [h]
        refine ⟨?_, ?_, ?_, rfl⟩
        · unfold timeWait; simp [hfa1']
        · unfold closing; simp [hac', hfs, hfa1']
        · unfold lastAck; simp [hac']
  · intro _ _
    rw [k.agreed, hproto, o_pss, hpeer_syns]
    exact hm.agreed_scaling_sync hft hnss
  · dsimp only [Fld.holds]
    intro _ _
    rw [k.agreed, k.ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hm.agreed_sync hft hnss
    -- the new log is established, so a crossed handshake was completed by a
    -- processed ACK of our SYN (`crossingAckSeen_of_established`)
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
    unfold crossingOptionsSettled
    rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
    rfl
  · exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact hackx
      k.has_rx_ack_window k.last_rx_ack_window hwinx
  · intro hs
    rw [k.fin]
    apply k.fin_of_close
    · intro he
      rw [he] at hs
      rcases hs with h | h | h | h | h <;> cases h
    · intro he
      rw [he] at hs
      rcases hs with h | h | h | h | h <;> cases h
  · -- The log is established: nothing to say about unsettled crossing SYNs.
    intro _ hne
    have hest' : established inc'.agreed inc'.proto = true := by
      rw [hproto, hagreed]
      unfold established
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
      exact hest1
    rw [hest'] at hne
    cases hne

#print axioms synRecv_go_log_fields

/-- **`settings_reads` of the processed SYN-RECEIVED row**: the row keeps its
settings (`SynRecvGoKeep.settings`) and the arrival and its reactions make no
SET call (`TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc`). -/
theorem synRecv_go_settings_reads {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hm : RowMatchesInc lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.settings_reads.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hset : ∀ e ∈ es, e.setting = false := by
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  exact TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := nm)
    hm.settings_reads hset k.settings

#print axioms synRecv_go_settings_reads

/-- **The replies owed after the arrival are owed before it**: the acceptable
segment processed in SYN-RECEIVED demands no new reply and settles what is owed
in place (`settleOwed` maps each owed reply to one), and the reaction's
`cwndReduced` events owe nothing (`owedReplies_cwnd`). -/
theorem synRecv_go_owed_ne {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hact : x.d.action = .process) (hacc : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hne : owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto ≠ []) :
    owedReplies inc.agreed inc.proto ≠ [] := by
  have hws := cwndOnly_proj hes
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) := by
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
      (inc.proto, .received x) = settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto)
    unfold TcpProtoSpec.owedStep demandedReply
    simp [hact, hph, hacc]
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
    proto_procInc inc x m es,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed1] at hne
  intro h0
  apply hne
  unfold settleOwed
  rw [h0]
  split <;> rfl

#print axioms synRecv_go_owed_ne

end Log

/-! ## The receive-side fields -/

section Recv

variable {B E : Type}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- **A segment without <FIN> leaves no peer FIN kept** on the processed SYN-RECEIVED
row: the old row keeps none (`hnoKept`) and the text stage of a FIN-free segment
holds none (`arrive_text_nofin_open_bytes_with_fin_frame`). -/
theorem synRecv_go_kept_none {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, c5, c6, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, hc6, -,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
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
  have hfl : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  obtain ⟨c6', hrun6, -, hnk6, -⟩ :=
    TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame (bufLaw laws) (runsLaw laws)
      c5 sg bytes (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
      (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
        (by rw [← hfl]; exact hsyn))
      (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
        (by rw [← hfl]; exact hfin))
      (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns')
      (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
      (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot) hbytes noKept5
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
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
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
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  intro inc'
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨h2, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, -, -⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
    hcms5, run6, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack
      hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv h2cms
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨-, hcold5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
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
  -- The text and FIN stage: an acceptable segment's (`text_fin_accept`); one the zero-window
  -- allowance lets through (`text_fin_zero_queue`, `text_fin_zero`).
  obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
      RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
      RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) := by
    rcases hverd with h0 | ⟨h0, hw0, -⟩
    · exact TcpLayerTopDataGeneralGoTextFin.text_fin_accept (bufLaw laws) (runsLaw laws)
        (c := c5) (x := x) hstate5 (by rw [h5recv]; exact hrfin) (by rw [hxseg]; exact hseg)
        hbytes (by rw [hxseg]; exact hdata) (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hfin)
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
        (Bool.or_eq_true_iff.mpr (Or.inl hest1)) hcms5
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hlo)
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
        (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 hearly5 noKept5 run6
    · have hz : c5.recv.edge.val = c5.recv.next.val := by
        rw [h5recv]; unfold rxRcvWnd at hw0; omega
      have hnacc : x.d.verdict ≠ .accept := by rw [hacc, h0]; intro h; cases h
      have hrq := TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (x := x) hstate5 (by rw [h5recv]; exact hrfin) (by rw [hxseg]; exact hseg)
        hbytes (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hfin) hnacc hq6 hz hcms5
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
        (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot) hrcv5 noKept5 run6
      exact ⟨hrq, TcpLayerTopDataGeneralGoTextFin.text_fin_zero (bufLaw laws) (runsLaw laws)
        (c := c5) (x := x) hstate5 (by rw [h5recv]; exact hrfin) (by rw [hxseg]; exact hseg)
        hbytes (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hfin) hnacc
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
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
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
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_recv_fields_fin state wf hm hph hlo hwnd hruns hroom hnot hseg hrst hsyn hack
      hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt hrwnd hq hes hest1
  · intro inc'
    have hst : c.state = .SynReceived := state
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
    obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
        hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
    have hst' := hstFin hfin
    have h3 := h3Fin hfin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
    have wf0 := wf
    unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
    obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rw [← hst']; exact h3
    obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
      hc6, post, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
    have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
      rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
    obtain ⟨-, hcold5, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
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
    have hkn := synRecv_go_kept_none state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin
      hverd hrfin hnoKept hbytes hgo hrun
    rw [hmin] at hruns
    have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) := by
      rw [hq, hkn, Option.toList_none, List.append_nil, hc']
    -- The text stage: an acceptable segment's text is taken (`text_open_accept`); one the
    -- zero-window allowance lets through is not (`text_open_zero_window`).
    obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
        RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) := by
      rcases hverd with h0 | ⟨h0, hw0, -⟩
      · obtain ⟨hrq, hrcv6, hbuf6, hearly6, -⟩ :=
          TcpLayerTopDataGeneralGoTextOpen.text_open_accept (bufLaw laws) (runsLaw laws) (c := c5)
            (x := x) (sg := sg) (sl := sg) (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
            (by rw [hxseg]; exact hseg) rfl rfl
            (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
              (by rw [← hseg.flags]; exact hsyn))
            (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
              (by rw [← hseg.flags]; exact hfin))
            hbytes (by rw [hxseg]; exact hdata) (by rw [hxseg]; exact hsyn)
            (Or.inl (by rw [hxseg]; exact hfin))
            (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
            (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (Bool.or_eq_true_iff.mpr (Or.inl hest1))
            (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
            (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hlo)
            (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
            (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 hearly5 noKept5 hc6
        exact ⟨hrq, hrcv6, hbuf6, hearly6⟩
      · have hz : c5.recv.edge.val = c5.recv.next.val := by
          rw [h5recv]; unfold rxRcvWnd at hw0; omega
        exact TcpLayerTopDataGeneralGoTextZero.text_open_zero_window (bufLaw laws) (runsLaw laws)
          post (by rw [h5recv]; exact hrfin) (by rw [hacc, h0]; intro h; cases h)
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
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc' : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hst : c.state = .SynReceived := state
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨h2, cms2⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  cases hfin : seg.header.flags.fin
  · obtain ⟨-, c3, c4, c5, c6, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, hc6, post,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
    have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
      rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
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
    have hfl : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    obtain ⟨c6', hrun6, -, hnk6, mark6⟩ :=
      TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame (bufLaw laws) (runsLaw laws)
        c5 sg bytes (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin)
        (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
          (by rw [← hfl]; exact hsyn))
        (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hfl]; exact hfin))
        (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns')
        (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact nxtEdge)
        (by rw [h5recv]; exact edge) (by rw [h5early, h5recv]; exact hnot) hbytes noKept5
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
  · obtain ⟨-, _, _, c5, c0, c6, -, -, -, -, -, h5st, h5recv, h5buf, -, h5fin, -, -, _,
      post, ⟨unheld, mark0⟩, tail, final⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack
        hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv cms2
    have hc' : c' = { c6 with incarnation.ack_owed := c'.ack_owed, owes := c'.owes } := by
      rcases final with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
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

open TcpLayerTopDataGeneralGoAckBuf (finAt) in
/-- **`written_eq` and `send_buf_bytes` of the processed SYN-RECEIVED row**:
the ACK stage drops the text the ACK covers from the send buffer
(`synRecv_go_ack_send`), the receive tail keeps the send side, and our FIN
is not sent (`hfin0`, `SynRecvEnv.fin`), so
`TcpLayerTopDataGeneralGoAckBuf.written_eq_go` and `send_buf_bytes_go` apply.
`hsmb` is the old row's `RowsInv.send_max_le_buf`. -/
theorem synRecv_go_send_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.written_eq.holds (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) ∧
    Fld.send_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0)
    hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, hsend, -, -, -, -, -, -, -, -, -, -, -, -, -, hbuf⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, -, -, hadv, hin2, -, -, h2una, -, -, -, -, -, -, -, h2len, h2bytes, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have hack_eq : c'.send.una = ack := by rw [hsend]; exact h2una
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, issUna, unaNxt, nxtMax, maxLimit, -⟩ := hConnected hft
  -- Our FIN is not sent.
  have hfinAt : finAt c = (match c.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) := by
    unfold finAt
    rcases hfin0 with h0 | h0 <;> rw [h0]
  have hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0) := by
    intro at' h
    rcases hfin0 with h0 | h0 <;> rw [h0] at h <;> cases h
  have hiu := congrArg UScalar.val hui
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le maxLimit (by unfold seq.LIMIT seq.FAR; decide)
  have huna'' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    simp only [hadv, ↓reduceIte]
    rw [hack_eq]
  have hts : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    simp only [hadv, ↓reduceIte]
    rw [hbuf, h2len, hfinAt, hts]
    omega
  have hbytes' : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt (bufLaw laws) c'.send_buffer k =
        ringByteAt (bufLaw laws) c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    intro j hj
    rw [hbuf] at hj ⊢
    simp only [hadv, ↓reduceIte]
    rw [h2bytes j hj, hfinAt, hts]
    congr 1
    rw [h2len] at hj
    omega
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hm hft hes hiss_max (by omega) (by omega)
      hmax_far hsmb hfinpos hin2 k.iss k.max huna'' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hm hft hes hiss_max (by omega) (by omega)
      hmax_far hsmb hfinpos hin2 k.iss k.fin huna'' hlen' hbytes'⟩

#print axioms synRecv_go_send_fields

open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv) in
/-- **`ts_sync` of the processed SYN-RECEIVED row** against the record's new
last log: the processed decision `x` (RFC 7323 sections 4.3 and 5.3, through
`TcpLayerTopDataGeneralGo.tsSync_snoc_open_take`, or `tsSync_snoc_open_untaken` for a
segment the zero-window allowance lets through, on the old row's
`SynRecvEnv` timestamp facts), the octets sent unchanged by a received
segment and its reaction (`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`), and
the clock, the agreement, Last.ACK.sent and the window's right edge kept by
every step of the run (the ACK stage `synRecv_go_ack_send`, `heard`, the ECN
steps, `arrive_text` through `arrive_text_ts_at`, the final `owes`). -/
theorem synRecv_go_ts_sync {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the decision
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process)
    (htsv : x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) := by
  apply TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l') (nm := nm') hes
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, h2recv, -, -, h2now, h2agr, h2rec, h2las,
    h2tsat, h2tsb⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 :=
    (TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo).1
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, -, -, -, keep, -, hst6, hc6,
    ackT, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst hsyn hack (fun _ => env.fin) hverd hrfin hnoKept hbytes hgo hrun
  have hfr := keep.frame
  unfold TcpLayerTopCloseArriveFinTake.TailFrame at hfr
  have f6 : c6.recv.edge = c5.recv.edge ∧ c6.send_cold = c5.send_cold := by
    rw [hfr]; exact ⟨rfl, rfl⟩
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  -- The receive test's parts.
  have hv : rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c seg = false := by
    cases h0 : rxMissing c seg
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  -- `heard` keeps the timestamp fields.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold := by
    by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hmask⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := by
        intro hi hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hi, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields.
  have h43 : c4.send_cold = c3.send_cold := by
    by_cases hon4 : rxInWin c seg = true ∧ c3.agreed.stamps = .On
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) c3 sg (by rw [h3nxt]; exact recvLimit)
      rw [hc4a hon4.1 hon4.2] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
    · have hoff : rxInWin c seg = true → c3.agreed.stamps = .Off := fun hi => by
        cases hs : c3.agreed.stamps
        · rfl
        · exact absurd ⟨hi, hs⟩ hon4
      rw [hc4b hoff]
  -- The text stage.
  have h6st : c6.state ≠ .TimeWait := by
    rcases hst6 with ⟨e, -⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩), -⟩
    · rw [e, h5st]
      rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    · rw [e]; intro h'; cases h'
    · rw [e]; intro h'; cases h'
  have h6cl : c6.state ≠ .Closed := by
    rcases hst6 with ⟨e, -⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩), -⟩
    · rw [e, h5st]
      rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    · rw [e]; intro h'; cases h'
    · rw [e]; intro h'; cases h'
  have h6ts : c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent := by
    rcases TcpLayerTopDataGeneralGo.arrive_text_ts_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst hc6 with (h | h) | h
    · exact absurd h h6st
    · exact absurd h h6cl
    · exact h
  have h6at := h6ts.1
  -- The fields of `c'`, against `c`.
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack
    (fun _ => env.fin) hverd hrfin hnoKept hbytes hgo hrun
  have hcagr : c'.agreed = c.agreed := k.agreed
  have hcnow : c'.now = c.now := k.now
  have hcedge : c'.recv.edge = c.recv.edge := by
    rw [hc']; change c6.recv.edge = c.recv.edge; rw [f6.1, h5recv]
  have hcnext : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hc']; have h := ackT.1; rw [h5recv] at h; exact h
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by
    rw [hc']
    change c6.send_cold.ts_bytes = c.send_cold.ts_bytes
    rw [f6.2, h54.2.2.2, h43, h3tsb]
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by
    rw [hc']
    change c6.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at
    rw [f6.2, h54.2.2.2, h43, h3tsat]
  -- The log.
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← hcagr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  -- RFC 7323 section 4.3: an acceptable segment's TSval is recorded (`note_timestamp`); one let
  -- through by the zero-window allowance is not taken and records nothing.
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ : ∃ tc',
      tsState inc.agreed (inc.proto ++ [.received x]) = some tc' ∧
      TcpLayerTopDataGeneralRx.TsSync c4 tc' ∧ c4.last_ack_sent = c.last_ack_sent ∧
      c4.now = c.now := by
    cases hin : rxInWin c seg
    · have e4 : c4 = c3 := hc4b (fun h => by rw [hin] at h; cases h)
      rw [e4]
      obtain ⟨tc', htc', hs⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken inc.agreed
        inc.proto (x := x) (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase)
        env.paws hon' (by rw [env.ts_now]; exact hon') htc hsync (by rw [hxseg]; exact hrst) hinv
        hinw (by rw [hxseg]; exact hin) (by rw [hxseg]; exact hmiss) hxt h3rec h3las h3at h3now
      exact ⟨tc', htc', hs, h3las, h3now⟩
    · exact TcpLayerTopDataGeneralGo.tsSync_snoc_open_take inc.agreed inc.proto
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws hon'
        (x := x) (by rw [env.ts_now]; exact hon') htc hsync (by rw [hxseg]; exact hseg)
        (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hrst) hact
        htsv hinv hinw (by rw [hxseg]; exact hin) (by rw [hxseg]; exact hmiss) hxt
        hlo recvLimit hwnd
        (by
          rw [hxseg]
          show seg.segLen ≤ 65537
          have h1 := hseg.text
          have h2 := hseg.text_le
          simp only [Segment.segLen, hsyn, Bool.false_eq_true, ↓reduceIte]
          split <;> omega)
        nxtEdge h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hin h3on)
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · rw [hctsb]; exact o2
  · rw [hctsat, hcnow]; exact o3
  · rw [hctsat, hctsb]; exact o5
  · intro t ht
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    have e1 : c'.ts_recent = c4.ts_recent := by
      rw [hc']; change c6.ts_recent = _; rw [h6ts.2.1]; exact h54.1
    have e2 : c'.last_ack_sent = c4.last_ack_sent := by
      rw [hc']; change c6.last_ack_sent = _; rw [h6ts.2.2]; exact h54.2.1
    have e3 : c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
      rw [hc']; change c6.recv_cold.ts_recent_at = _; rw [h6at, h54.2.2.1]
    have e4 : c'.now = c4.now := by rw [hcnow, h4now]
    rw [e1, e2, e3, e4]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las, hcedge]; exact h8

#print axioms synRecv_go_ts_sync

/-- The ACK stage of a SYN-RECEIVED row keeps the delayed-ACK timer and the
reports: `accept_ack` on `synAckedRow` (`accept_ack_stage_detail_spec`) keeps
them, and without a sent FIN (`hfin0`) the stage's row is its result. -/
theorem synRecv_go_ack_timer {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    c2.timers.ack = c.timers.ack ∧ c2.reports = c.reports := by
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
  obtain ⟨step3, c3', r, hrun3, -, -, -, -, r_rep, -, -, r_tack, -, -, -, -, -, -, -, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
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
  rw [(r_after.1 hnf).2]
  exact ⟨r_tack, r_rep⟩

#print axioms synRecv_go_ack_timer

/-- **`ack_allowance_sync` and `ack_timer_unacked` of the processed
SYN-RECEIVED row**: the steps before the text stage keep the receiving side
and the delayed-ACK timer (`synRecv_go_ack_timer`,
`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape`); the text stage on the
row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 raises the octets not yet
acknowledged by at most one (`TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open`,
then `TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react`) and arms the
timer only over unacknowledged text (`TcpLayerTopDataGeneralGo.arrive_text_arm_open`,
from the old row's `ack_timer_unacked`); the final `owes` step keeps both. -/
theorem synRecv_go_ack_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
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
    (hact : x.d.action = .process) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.ack_timer_unacked.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have h2ack := (synRecv_go_ack_timer state wf hfin0 hgo).1
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, h5recv, -, -, -, -, -, -, -, ackT, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨-, -, -, -, h5ack, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [h5ack, h2ack, h5recv]
    exact hm.ack_timer_unacked hft hnss
  refine ⟨?_, ?_⟩
  · refine TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hm hft hnss
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)
      (TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es) rfl hact ?_
    rw [hc']
    change c6.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1
    rw [← h5recv]
    exact ackT.2.2.1
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.timers.ack ≠ seq.FAR →
      0 < c'.recv.unacknowledged.val
    intro _ _
    rw [hc']
    exact ackT.2.2.2.1 hU5

#print axioms synRecv_go_ack_fields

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
    (hxseg : x.seg = seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.rx_urgent_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.rx_urgent_floor.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨h2, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, -, -⟩ := synRecv_go_ack_send state wf hgo
  have h2rep := (synRecv_go_ack_timer state wf hfin0 hgo).2
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  obtain ⟨-, c3, c4, c5, c0, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, -, -,
    -, -, -, post0, -, hcase, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack
      hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv h2cms
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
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
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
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
  -- `note_urgent` reads the URG bit alike on the segment and on the segment without its FIN.
  have hslu : ((sg.flags &&& arrive.URG) != 0#u8) =
      (((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) != 0#u8) := by
    rw [TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag (TcpLayerArrive.has_urg sg.flags),
      TcpLayerTopDataGeneralGoTextUrg.bne_zero_eq_flag
        (TcpLayerArrive.has_urg (TcpLayerTopCloseArriveFinTake.finFree sg).flags),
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
    obtain ⟨-, -, -, -, hurg, hfloor1, hfloor2⟩ :=
      TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x)
        (sl := sg)
        hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open
        (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0)
        (by rw [hxseg]; exact hseg) rfl hslu hurgp hact (phase_synchronized_of_established hest1)
        hnxt (fun _ => htl)
    exact ⟨hurg, hfloor1, hfloor2⟩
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
delivered stream and the urgent offset (`receive_obs_cwnd`). `hurgp` is the
segment's urgent pointer; `hest1` is `synRecv_go_established`. -/
theorem synRecv_go_urgent_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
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
    (hxseg : x.seg = seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.rx_urgent_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.rx_urgent_floor.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  rcases Bool.eq_false_or_eq_true seg.header.flags.fin with hfin | hfin
  · exact synRecv_go_urgent_fields_fin state wf hm hph hfin0 hlo hwnd hruns hroom hnot hseg hrst
      hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hurgp hact hnxt hes hest1
  · have hst : c.state = .SynReceived := state
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
    obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
        hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
    have hst' := hstFin hfin
    have h3 := h3Fin hfin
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
    obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, -, -, -, post,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
        hlo recvLimit hwnd recvRing hruns hroom nxtEdge
        edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
    have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
      rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
    obtain ⟨hc5s, hcold5, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
    have hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
      rw [hcold5, h2cold]
    have hrep5 : c5.reports = c.reports := by
      rw [← h2rep, hc5s]
    have h5open : c5.state ≠ .Closed := by
      rw [h5st]; rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    obtain ⟨-, -, -, -, hurg, hfloor1, hfloor2⟩ :=
      TcpLayerTopDataGeneralGo.go_text_urgent_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x)
        (sl := sg)
        hm hft hnss (by rw [hph]; intro h; cases h) hrfin h5recv hsig5 hrep5 h5buf h5open
        (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post)
        (by rw [hxseg]; exact hseg) rfl rfl hurgp hact (phase_synchronized_of_established hest1)
        hnxt (fun _ => by rw [hc']; exact ⟨rfl, rfl, rfl⟩)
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
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hlift, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  obtain rfl : ack = ack0 := TcpLayerArrive.ok_inj (hlift.symm.trans hlift0)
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
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hurg, -⟩ := core
  obtain ⟨step3, c3', r, hrun3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r_timers, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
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
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, hlift, -, -, -, -, -, h2una, -, -, -, -, -, -, h2recv, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>, changes only `TailFrame`'s fields
  -- (`open_tail_frame`), which keep the send-side cold state.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, frame, -, -, -, -, -,
    hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 h2recv (fun _ => cms2)
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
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
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hui : c.send.una = c.send.iss)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)))
    (hurg : c'.send_cold.urgent = c.send_cold.urgent)
    (huact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (c'.send.una >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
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
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, -, -, -, -, -, -, h2una, -, -, -, -, -, -, -, h2len, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have hack_eq : c'.send.una = ack := by rw [hsend]; exact h2una
  have hts : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have hav := congrArg UScalar.val hack_eq
  rw [hbuf, h2len]
  rw [← hts]
  omega

#print axioms synRecv_go_send_len

/-- **The slot rows of the processed SYN-RECEIVED row**: the ACK stage is
`accept_ack` on the row `synAckedRow` makes
(`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec`: the cold
mask stays sound, the send ring, the SACK table, the RTT estimator and the
congestion state stay well formed, SND.NXT moves to at most SND.MAX, the ends,
the cached checksum and segment length, the ACK delay and the challenge count
are kept); the pre-text steps keep the send side and the cold mask sound
(`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape`); the text stage keeps
the cold mask sound (`TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec`)
and moves RCV.NXT up to at most the edge with the text it takes
(`TcpLayerTopDataProcText.TakeTextBytesPost`); the final step raises `owes`
for unsent octets (`tailOwes`). The receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_tail_rows {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    ColdMaskSound c' ∧
    RingWf (bufLaw laws) c'.recv_buffer ∧ RingWf (bufLaw laws) c'.send_buffer ∧
    ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length ∧
    ((bufLaw laws).view c'.send_buffer.storage).length =
      ((bufLaw laws).view c.send_buffer.storage).length ∧
    ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length ∧
    ((runsLaw laws).view c'.sacked.rows).length = ((runsLaw laws).view c.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
    RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val + (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧ c'.challenge = c.challenge ∧
    c'.recv.irs = c.recv.irs ∧ c.recv.next.val ≤ c'.recv.next.val ∧
    c'.recv.next.val ≤ c'.recv.edge.val ∧ c'.recv.edge = c.recv.edge ∧
    c'.recv.edge.val - c'.recv.next.val ≤
      ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.send.window.val ≤ 1073741824 ∧ c'.send.max_window.val ≤ 1073725440 ∧
    c'.rtt_config = c.rtt_config ∧ (RttProofs.tcp c'.rtt).Bounded ∧
    TxChecksumAndMtuOk c' ∧ CongestionWf c'.congestion c'.cc.cubic ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true)) ∧
    (c'.send.window = 0#u64 → c.retrans.probe_seen = true → c'.probe_answered = .Yes) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) ∧
    (c.idle = .On →
      c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c2.ack_owed = c.ack_owed ∧
    (c'.karn.active = true → c.karn.active = true ∧ c'.send.una.val < c.karn.seq.val) ∧
    (c.send.una = c.send.iss →
      ∃ (ack : U64) (xr : conn.Conn B E) (valid : (RttProofs.config xr.rtt_config).Valid),
        seq.lift_seq c.send.una sg.ack = ok ack ∧ c.send.una.val < ack.val ∧
        xr.rtt_config = c.rtt_config ∧ fictionet_core.rtt.Tcp.begin_data c.rtt = ok xr.rtt ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst xr sg.stamps ack c'.rtt valid ∧
        xr.now = c.now ∧ xr.incarnation.karn = c.incarnation.karn ∧
        xr.incarnation.agreed = c.incarnation.agreed ∧
        xr.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, maxWindow, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, txOk, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  -- The ACK check: `accept_ack` on the row `synAckedRow` makes.
  obtain ⟨ack0, hlift0, hout, hle0, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack0.val := by
    by_contra h
    have := hout (Or.inl (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack0.val ≤ c.incarnation.send.max.val := by
    by_contra h
    have := hout (Or.inr (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have advancing : c.incarnation.send.una.val < ack0.val := by
    by_contra h
    have := hle0 hin1 hin2 (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, hw, hmw, -, def0, mask, hacc⟩ := hadv0 hin1 hin2 advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack0 cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack0 cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack0.val ∧
      ack0.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  have hrow := TcpLayerTopHandshakeSynRecvGoTail.synRecv_ack_row c state wf sg sack sack_len
    w mw wl1 ack0 cm advancing hin2 mask run'
  have answer := TcpLayerTopCloseArriveAckSyncSpec.accept_ack_probe_answer_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight run'
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  subst sameNext
  -- The RTT state after the ACK of our SYN (RFC 6298 sections 2 and 5.7).
  obtain ⟨step7, c7, run7, synObs⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_syn_observation_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, same7⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run7.symm.trans run'))
  obtain ⟨mask2, def2, cong2, rtt2, rcfg2, ring2, slen2, sack2, klen2, iss2, una2, max2, next2, mw2, -, now2,
    ends2, -, sum2, len2, -, idle2, -, -, -, ad2, -, -, pu2, -, -, -, -, -, -, -, -, -, -, ch2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, afterAck⟩ := core
  dsimp only at afterAck
  -- The Karn marker after the ACK: active only if active before and not covered.
  have karnA := TcpLayerTopCloseArriveAckSyncSpec.accept_ack_advancing_karn_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight run' advancing
  -- The ACK stage keeps `owes` (ESTABLISHED, or FIN-WAIT-1 moved to FIN-WAIT-2).
  have owes2 : c2.owes = c.owes := by
    rcases Bool.eq_false_or_eq_true (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val else opened.send.una.val) > at'.val)
        | _ => false) with done | done
    · rcases openedState with e | f
      · exact ((afterAck.2 done).2.2.2 (by rw [e]; nofun) (by rw [e]; nofun) (by rw [e]; nofun)).2.2.1
      · exact ((afterAck.2 done).1 f).2.2.2.1
    · exact (afterAck.1 done).2.2.1
  have ackOwed2 : c2.ack_owed = c.ack_owed := by
    rcases Bool.eq_false_or_eq_true (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val else opened.send.una.val) > at'.val)
        | _ => false) with done | done
    · rcases openedState with e | f
      · exact ((afterAck.2 done).2.2.2 (by rw [e]; nofun) (by rw [e]; nofun) (by rw [e]; nofun)).2.2.2.1
      · exact ((afterAck.2 done).1 f).2.2.2.2.1
    · exact (afterAck.1 done).2.2.2.1
  have hst2 : c2.state ≠ .Closed := by
    rcases hrow.2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
    keep, -, hst6d, hc6, ⟨nmono6, room6, -, -, -⟩, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst hsyn hack ownFin hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -, -, -, -, -, -, -, h5mask, h5def, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [hrow.1]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have mask5 := h5mask mask2
  have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, h5fin]
    exact hnoKept
  have hskip : ∀ pos : U64, seq.lift_seq c5.recv.next sg.seq = ok pos →
      c5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos liftRun
    have hb : c5.recv.next.val < 2 ^ 62 := by rw [h5recv, ← limit]; exact recvLimit
    obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c5.recv.next sg.seq hb)
    rw [liftRun] at liftedRun
    obtain rfl := TcpLayerArrive.ok_inj liftedRun
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  obtain ⟨c6', run6, mask6, def6, ring6, rlen6, -, elen6, -, ⟨-, hedge6, nedge6, runs6⟩, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) c5 sg bytes (by rw [h5st]; exact hrow.2)
      (by rw [h5recv]; exact hrfin) mask5 (by rw [h5buf]; exact recvRing)
      (by rw [h5early, h5recv, h5buf]; exact hruns) (by rw [h5recv]; exact nxtEdge)
      (by rw [h5recv]; exact recvLimit) (by rw [h5recv]; exact edge) hbytes hskip noKept5
      (by have := hseg.text_le; omega)
  rw [hc6] at run6
  obtain rfl := TcpLayerArrive.ok_inj run6
  have hfr := keep.frame
  unfold TcpLayerTopCloseArriveFinTake.TailFrame at hfr
  -- What the processed row keeps from the ACK stage's row.
  have e_sb : c'.send_buffer = c2.send_buffer := by rw [hc', hfr, hc5s]
  have e_sk : c'.sacked = c2.sacked := by rw [hc', hfr, hc5s]
  have e_ad : c'.ack_delay_ms = c2.ack_delay_ms := by rw [hc', hfr, hc5s]
  have e_ch : c'.challenge = c2.challenge := by rw [hc', hfr, hc5s]
  have e_send : c'.send = c2.send := by rw [hc', hfr, hc5s]
  have e_rcfg : c'.rtt_config = c2.rtt_config := by rw [hc', hfr, hc5s]
  have e_rtt : c'.rtt = c2.rtt := by rw [hc', hfr, hc5s]
  have e_cong : c'.congestion = c2.congestion := by rw [hc', hfr, hc5s]
  have e_cc : c'.cc = c2.cc := by rw [hc', hfr, hc5s]
  have e_ends : c'.ends = c2.ends := by rw [hc', hfr, hc5s]
  have e_sum : c'.tx_base_sum = c2.tx_base_sum := by rw [hc', hfr, hc5s]
  have e_len : c'.tx_max_len = c2.tx_max_len := by rw [hc', hfr, hc5s]
  have e_rb : c'.recv_buffer = c6.recv_buffer := by rw [hc']
  have e_early : c'.early = c6.early := by rw [hc']
  have e_recv : c'.recv = c6.recv := by rw [hc']
  have hirs6 : c6.recv.irs = c5.recv.irs := by rw [hfr]
  have hirs : c'.recv.irs = c.recv.irs := by rw [e_recv, hirs6, h5recv]
  have hedge' : c'.recv.edge = c.recv.edge := by rw [e_recv, hedge6, h5recv]
  have hnextR : c'.recv.next = c6.recv.next := by rw [e_recv]
  rw [h5recv] at nmono6 room6
  rw [h5buf] at rlen6 room6
  rw [h5early] at elen6
  have hst6 : c6.state ≠ .Closed := by
    rcases hst6d with ⟨e, -⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩), -⟩
    · rw [e, h5st]; exact hst2
    · rw [e]; intro h; cases h
    · rw [e]; intro h; cases h
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by norm_num
  obtain ⟨-, -, -, -, -, -, -, -, -, -, mwA, winA, -⟩ := synRecv_go_ack_send state wf hgo
  have hnext2 : c2.send.una.val ≤ c2.send.next.val ∧ c2.send.next.val ≤ c2.send.max.val := by
    rw [una2, next2, max2]
    change c.send.una.val < ack0.val at advancing
    simp only [show opened.send.una.val < ack0.val from advancing, ↓reduceIte]
    change c.send.next.val ≤ c.send.max.val at nxtMax
    change ack0.val ≤ c.send.max.val at hin2
    by_cases h2 : opened.send.next < ack0
    · simp only [h2, ↓reduceIte]; exact ⟨le_refl _, hin2⟩
    · simp only [h2, ↓reduceIte]
      have h3 : ¬ c.send.next.val < ack0.val := h2
      change ack0.val ≤ c.send.next.val ∧ c.send.next.val ≤ c.send.max.val
      exact ⟨by omega, nxtMax⟩
  -- The keep-alive bookkeeping the steps after `heard` keep.
  have k34 : c4.probes_unanswered = c3.probes_unanswered ∧ c4.last_heard = c3.last_heard ∧
      c4.keep_alive_from = c3.keep_alive_from := by
    cases hin : rxInWin c seg
    · rw [hc4b (fun h => by rw [hin] at h; cases h)]; exact ⟨rfl, rfl, rfl⟩
    · cases hs : c3.agreed.stamps
      · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl⟩
      · have hnext3 : c3.incarnation.recv.next.val < seq.LIMIT.val := by
          obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
          rw [hc3] at hc3'
          obtain rfl := TcpLayerArrive.ok_inj hc3'
          rw [hc3eq]
          show c2.recv.next.val < _
          rw [hrow.1]; exact recvLimit
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c3 sg hnext3
        rw [hc4a hin hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl⟩
        | some q0 =>
          rcases q0 with ⟨_, _⟩
          rintro ⟨_, -, hform⟩
          rw [hform]
          split <;> exact ⟨rfl, rfl, rfl⟩
  have k45 : c5.probes_unanswered = c4.probes_unanswered ∧ c5.last_heard = c4.last_heard ∧
      c5.keep_alive_from = c4.keep_alive_from := by
    by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      rw [TcpLayerArrive.ok_inj hm5]
      exact ⟨rfl, rfl, rfl⟩
    · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := by
        intro hin hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hin, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl⟩
  have k56 : c6.probes_unanswered = c5.probes_unanswered ∧ c6.last_heard = c5.last_heard ∧
      c6.keep_alive_from = c5.keep_alive_from := by
    rw [hfr]; exact ⟨rfl, rfl, rfl⟩
  have k_c' : c'.probes_unanswered = c6.probes_unanswered ∧ c'.last_heard = c6.last_heard ∧
      c'.keep_alive_from = c6.keep_alive_from := by
    rw [hc']; exact ⟨rfl, rfl, rfl⟩
  have hroom' : c'.recv.edge.val - c'.recv.next.val ≤
      ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
    rw [hedge', hnextR, e_rb, rlen6]
    exact room6
  refine ⟨?_, by rw [e_rb]; exact ring6, by rw [e_sb]; exact ring2,
    by rw [e_rb]; exact rlen6, by rw [e_sb, slen2]; rfl, by rw [e_early]; exact elen6,
    by rw [e_sk, klen2]; rfl,
    by show RunsInv (runsLaw laws) c'.sacked (c'.send.una.val + 1) c'.send.max.val
       rw [e_sk, e_send]; exact sack2,
    ?_, by rw [e_ad, ad2]; rfl, by rw [e_ch, ch2]; rfl, hirs,
    by rw [hnextR]; exact nmono6, by rw [e_recv]; exact nedge6, hedge', hroom',
    by rw [e_send]; exact hnext2.1, by rw [e_send]; exact hnext2.2,
    by rw [e_send, winA]; omega,
    by rw [e_send, mwA]; exact max_le maxWindow hprod,
    by rw [e_rcfg, rcfg2]; rfl, by rw [e_rtt]; exact rtt2,
    by unfold TxChecksumAndMtuOk; rw [e_ends, e_sum, e_len, ends2, sum2, len2]; exact txOk,
    by rw [e_cong, e_cc]; exact cong2, ?_, ?_, ?_, ?_, ?_, ?_, ackOwed2, ?_, ?_, ?_⟩
  · rw [hc']
    exact ⟨fun hcold => mask6.1 hcold, mask6.2⟩
  · rw [e_early, e_recv, e_rb]
    exact runs6
  · intro hlt
    -- A segment the zero-window allowance lets through raises `owes` with the ACK it owes.
    rcases hfinal with ⟨-, u, hu, hc'u⟩ | ⟨-, hc'z⟩
    swap
    · subst hc'z; rfl
    have hu' := TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c6
    obtain ⟨u', hu'run, hu'val⟩ := hu'
    rw [hu] at hu'run
    obtain rfl := TcpLayerArrive.ok_inj hu'run
    have e6_send : c6.send_buffer = c'.send_buffer ∧ c6.send = c'.send := by rw [hc']; exact ⟨rfl, rfl⟩
    have hpos : u.val > 0 := by
      rw [hu'val]
      change c6.send_buffer.len.val - (c6.send.next.val - c6.send.una.val) > 0
      rw [e6_send.1, e6_send.2]
      omega
    rw [hc'u]
    show (c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u) = true
    unfold TcpLayerTopDataGeneralGo.tailOwes
    simp [hpos]
  · -- `owes` is only raised and the deferred bit is kept
    have hdef' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have e1 : c'.cold_mask = c6.cold_mask := by rw [hc']
      rw [e1, def6]
      split
      next h => exact absurd h hst6
      next =>
        rw [h5def, def2]
        split
        next h => exact absurd h hst2
        next => exact def0
    have howes' : c.owes = true → c'.owes = true := by
      intro h
      rcases hfinal with ⟨-, u, -, hc'u⟩ | ⟨-, hc'z⟩
      · have e : c6.owes = c2.owes := by rw [hfr, hc5s]
        rw [hc'u]
        show (c6.owes || _) = true
        rw [e, owes2, h]; rfl
      · subst hc'z; rfl
    rintro (h | h)
    · exact Or.inl (howes' h)
    · exact Or.inr (by rw [hdef']; exact h)
  · -- the probe answer: the ACK stage's, kept by the receive tail
    have e_pa : c'.probe_answered = c2.probe_answered := by rw [hc', hfr, hc5s]
    rw [e_pa]; exact answer.1
  · intro w0 seen
    have e_pa : c'.probe_answered = c2.probe_answered := by rw [hc', hfr, hc5s]
    have hissu : c2.send.iss.val < c2.send.una.val := by
      rw [iss2, una2]
      have hadv' : opened.send.una.val < ack0.val := advancing
      simp only [hadv', ↓reduceIte]
      have : c.send.iss.val ≤ c.send.una.val := issUna
      have : c.send.una.val < ack0.val := advancing
      change c.send.iss.val < ack0.val
      omega
    rw [e_pa]; exact answer.2 hissu (by rw [← e_send]; exact w0) seen
  · -- `heard` with idle off leaves the row as the ACK stage left it
    intro hoff
    have hoff2 : c2.idle = .Off := idle2.trans hoff
    have hc32 : c3 = c2 := by
      have h := hc3
      unfold alive.Conn.heard at h
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
      simp only [hoff2, Bool.false_eq_true, ↓reduceIte] at h
      exact (TcpLayerArrive.ok_inj h).symm
    exact k_c'.1.trans (k56.1.trans (k45.1.trans (k34.1.trans (by rw [hc32]; exact pu2))))
  · -- `heard` with idle on clears the probes and hears the segment now
    intro hon
    have hon2 : c2.idle = .On := idle2.trans hon
    let heardRow : conn.Conn B E :=
      { c2 with incarnation := {
          c2.incarnation with
          keep_alive_owed := .No
          probes_unanswered := 0#u8
          last_heard := c2.now
          keep_alive_from := c2.now } }
    have hheard : alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now =
        alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst heardRow := by
      unfold alive.Conn.heard
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
      simp only [hon2, ↓reduceIte, heardRow]
    have h := hc3
    rw [hheard] at h
    obtain ⟨_, _, harm, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst heardRow
    rw [harm] at h
    have e3 := (TcpLayerArrive.ok_inj h).symm
    refine ⟨?_, ?_, ?_⟩
    · exact k_c'.1.trans (k56.1.trans (k45.1.trans (k34.1.trans (by rw [e3]))))
    · exact k_c'.2.1.trans (k56.2.1.trans (k45.2.1.trans (k34.2.1.trans (by rw [e3]; exact now2))))
    · exact k_c'.2.2.trans (k56.2.2.trans (k45.2.2.trans (k34.2.2.trans (by rw [e3]; exact now2))))
  · -- the Karn marker: the ACK stage's, kept by the receive tail
    intro hact
    have e_karn : c'.karn = c2.karn := by rw [hc', hfr, hc5s]
    rw [e_karn] at hact
    obtain ⟨act0, hlt, -⟩ := karnA.2.2 hact
    refine ⟨act0, ?_⟩
    rw [e_send, una2]
    simp only [show opened.send.una.val < ack0.val from advancing, ↓reduceIte]
    exact hlt
  · -- the RTT state: the ACK stage's, kept by the receive tail
    intro hui
    have e_rtt' : c'.rtt = c7.rtt := by rw [same7]; exact e_rtt
    obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := synObs hui advancing
    refine ⟨ack0, xr, valid, hlift0, advancing, cfg, began, ?_, xnow, xkarn, xagr, xoff⟩
    rw [e_rtt']
    exact obs
  · -- the deferred bit is kept (COLD_DEFERRED, read by the host step)
    have e1 : c'.cold_mask = c6.cold_mask := by rw [hc']
    rw [e1, def6]
    split
    next h => exact absurd h hst6
    next =>
      rw [h5def, def2]
      split
      next h => exact absurd h hst2
      next => exact def0

#print axioms synRecv_go_tail_rows

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj) in
/-- **`alive_sync` of the processed SYN-RECEIVED row** against the record's new
last log: `alive_sync_proc` with the keep-alive bookkeeping of the run
(`synRecv_go_tail_rows`: `heard` clears the probes and hears the segment now with
idle on; with idle off the probes are the old row's, none with keep-alives off,
`RowReads.ka_off_probes`) and the zero-window probe answer
(`TcpLayerTopDataGeneralGoProcProbe.zwp_of_probeSync` on the old row's
`RowReads.probe_sync`, the ACK stage's probe answer, and the window read against
the log with the arrival, `adoptedZero_of_snd_sync` on `synRecv_go_snd_sync`). -/
theorem synRecv_go_alive_sync {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hreads : TcpLayerTopRowReads.RowReads c inc)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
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
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    r_pa1, r_pa2, r_off, r_on, -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_iff, -, -, w_four⟩ := wf0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -, -, o_lh, -⟩ :=
    w_four hft
  have hsnd0 := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m) (es := []) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
    hxseg hact (fun _ h => absurd h List.not_mem_nil)
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hntw : c'.state ≠ .TimeWait := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hiu' : c'.send.iss.val < c'.send.una.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss; have := congrArg UScalar.val hui
    omega
  have hwnd' := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd0 hft' hntw hiu' k.una_le
  have hzwp := TcpLayerTopDataGeneralGoProcProbe.zwp_of_probeSync hreads.probe_sync hft r_pa1 r_pa2
    hwnd'
  have hprobes : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (r_on hid).1
    | Off => exact (r_off hid).trans (hreads.ka_off_probes hft (o_iff.mp hid).1)
  have hheard : c'.idle = .On → c'.last_heard = c.now ∧ c'.keep_alive_from = c.now :=
    fun hon => (r_on (k.idle.symm.trans hon)).2
  exact TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (l' := l') (nm := nm) (nm' := nm')
    hm.alive_sync hft (cwndOnly_proj hes) hact (by rw [hxseg]; exact hack) hxt o_lh o_kaf k.idle
    hprobes hheard hzwp

#print axioms synRecv_go_alive_sync

open TcpLayerTopCloseArriveClosingGoMatch (AckArmed) in
/-- **The delayed-ACK deadlines of the processed SYN-RECEIVED row against the log
with the arrival** (RFC 9293 section 3.8.6.3: an ACK within 500 ms, or owed now).
An older entry keeps the deadline the old row gave it (`hold`, `DueInv.ack_deadline_armed`):
an owed ACK stays owed through the run and raises `owes` (`tailOwes`), and the
delayed-ACK timer is the old row's or newly armed when it was off. The arrival
itself, when it moves RCV.NXT (`needsAck`), leaves the ACK owed or the timer armed
at now plus `ack_delay_ms <= 200` (`TcpLayerTopDataGeneralGo.arrive_text_arm_open`;
the ACK stage keeps the timer, `synRecv_go_ack_timer`). -/
theorem synRecv_go_ack_armed {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm0 : Nat} {l l0 l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {clock clock' : Nat}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hxt : x.t = c.now.val)
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' ∧
      (c.ack_owed = true → c'.ack_owed = true) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0)
    hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have h2ack := (synRecv_go_ack_timer state wf hfin0 hgo).1
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, _, _, _, _, _, _, _, hdelay, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, h5recv, -, -, -, keep, -, -, -,
    ⟨-, -, -, -, armX⟩, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -, -, -, h5ack, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have hfr := keep.frame
  unfold TcpLayerTopCloseArriveFinTake.TailFrame at hfr
  have a_now : c6.now = c5.now := by rw [hfr]
  have a_delay : c6.ack_delay_ms = c5.ack_delay_ms := by rw [hfr]
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [h5ack, h2ack, h5recv]
    exact hm.ack_timer_unacked hft hnss
  obtain ⟨a_owed, a_arm⟩ := armX hU5
  -- What the run before the text keeps.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    owed2, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, r_ad, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have e5owed : c5.ack_owed = c.ack_owed := by
    have e : c5.ack_owed = c2.ack_owed := by rw [hc5s]
    exact e.trans owed2
  have e5ack : c5.timers.ack = c.timers.ack := h5ack.trans h2ack
  have e6 : c'.timers = c6.timers ∧ c'.now = c6.now ∧
      c'.ack_delay_ms = c6.ack_delay_ms ∧ c'.recv = c6.recv := by
    rw [hc']; exact ⟨rfl, rfl, rfl, rfl⟩
  -- An acceptable segment leaves the ACK owed as the text stage did; one the zero-window
  -- allowance lets through owes an ACK, and either way an ACK owed raises `owes`.
  have a1 : c'.ack_owed = true → c'.owes = true := by
    intro ha
    rcases hfinal with ⟨-, u, -, hc'u⟩ | ⟨-, hc'z⟩
    · have ha' : c6.ack_owed = true := by rw [hc'u] at ha; exact ha
      rw [hc'u]
      show (c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u) = true
      simp [TcpLayerTopDataGeneralGo.tailOwes, ha']
    · subst hc'z; rfl
  have a6 : c6.ack_owed = true → c'.ack_owed = true := fun h => by
    rcases hfinal with ⟨-, u, -, hc'u⟩ | ⟨-, hc'z⟩
    · rw [hc'u]; exact h
    · subst hc'z; rfl
  have a2 : c.ack_owed = true → c'.ack_owed = true := fun h =>
    a6 (a_owed (by rw [e5owed]; exact h))
  have hdelay' : c5.ack_delay_ms.val ≤ 200 := by
    rw [← a_delay, ← e6.2.2.1, r_ad]; exact hdelay
  have hnow5 : c5.now = c.now := by rw [← a_now, ← e6.2.1, k.now]
  refine ⟨?_, a2⟩
  -- RCV.NXT after the arrival, against the log with it.
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hnil : ∀ e ∈ ([] : List (Entry Msg)), ReactEntry e := fun _ h => absurd h List.not_mem_nil
  have hsnd0 := synRecv_go_snd_sync (l' := l') (nm' := nm) (m := m) (es := []) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
    hxseg hact hnil
  have hest1 := synRecv_go_established k hph hui hsynx hnil hsnd0
  obtain ⟨-, hrcv', -, -⟩ := synRecv_go_recv_fields (l' := l') (nm' := nm) (m := m) (es := [])
    state wf hm hph hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo
    hrun hxseg hdata hact hacc hnxt hrwnd hq hnil hest1
  have hft' : HasFourTuple c'.state := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨rs', hrs', hrs'n, -⟩ := hrcv' hft' hnss'
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
  rw [hp1, ha1] at hrs'
  have hst' : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    refine ⟨?_, ?_, hnss'⟩ <;> rcases k.live_state with h | h | h | h | h <;> rw [h] <;>
      intro h' <;> cases h'
  intro idx rx hidx hneed hnoack
  refine ⟨hst'.1, hst'.2.1, hst'.2.2, ?_⟩
  by_cases hlt : idx < inc.proto.length
  · -- An older entry keeps its deadline.
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
    have hnoack' : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
      intro k tx hk hkt
      have hk' : k < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hkt
        cases hkt
      apply hnoack k tx hk
      rw [List.getElem?_append_left hk']; exact hkt
    obtain ⟨-, -, -, hd⟩ := hold idx rx hidx hneed hnoack'
    rcases hd with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ht, hlt'⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · rcases a_arm with ho | ⟨a_timer, -⟩
      · exact Or.inl ⟨a6 ho, a1 (a6 ho)⟩
      rcases a_timer with e | ⟨e1, -⟩
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [e6.1, e, e5ack]; exact ht
        · rw [e6.1, e, e5ack]; exact hlt'
      · exact absurd (e5ack.symm.trans e1) ht
  · -- The arrival itself.
    have hidx' : idx = inc.proto.length := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hidx
      cases hidx
    subst hidx'
    rw [List.getElem?_append_right (Nat.le_refl _)] at hidx
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq]
      at hidx
    rw [← hidx] at hneed ⊢
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hneed
    -- An ACK owed by the text stage, or by the zero-window allowance.
    rcases a_arm with ho | ⟨a_timer, a_moved⟩
    · exact Or.inl ⟨a6 ho, a1 (a6 ho)⟩
    rcases hfinal with ⟨-, u, -, hc'u⟩ | ⟨-, hc'z⟩
    swap
    · have hz : c'.ack_owed = true := by subst hc'z; rfl
      exact Or.inl ⟨hz, a1 hz⟩
    -- `needsAck`: RCV.NXT moved.
    have hmoved : c6.recv.next ≠ c5.recv.next := by
      intro heq'
      have hrs := env.rcv
      have hrsn := env.rcv_next
      have hstep : receiveState inc.agreed (inc.proto ++ [.received x]) =
          receiveStep inc.agreed (receiveState inc.agreed inc.proto) (inc.proto, .received x) := by
        unfold receiveState
        rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append]
        rfl
      unfold needsAck at hneed
      rw [hrs] at hneed hstep
      rw [hstep] at hrs'
      simp only [receiveStep] at hrs'
      cases hq' : receiveArrival inc.agreed inc.proto (some rs) x with
      | none => rw [hq'] at hneed; simp at hneed
      | some q =>
        rw [hq'] at hneed hrs'
        simp only [Option.map_some, Option.some.injEq] at hrs'
        subst hrs'
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hneed
        have h1 := hneed.2
        rw [hrsn] at h1
        have h2 : q.next = UInt32.ofNat c'.recv.next.val := hrs'n
        rw [h2, e6.2.2.2, heq', h5recv] at h1
        simp [rxRcvNxt, TcpProtoSpec.SendStream.lt32_self] at h1
    rcases a_timer with e' | ⟨-, e2, e3⟩
    · exact absurd e' (a_moved hmoved)
    · refine Or.inr (Or.inr ⟨by rw [e6.1]; exact e2, ?_⟩)
      rw [e6.1, e3, hnow5, hxt]
      unfold ackDelayMs
      omega

#print axioms synRecv_go_ack_armed

/-! ## Nothing outstanding after the ACK

A SYN-RECEIVED row has sent at most its SYN,ACK (`RowReads.synrecv_max`:
SND.MAX <= ISS + 1). The acceptable ACK moves SND.UNA past ISS and not past
SND.MAX, so after it SND.UNA = SND.MAX = ISS + 1: nothing is outstanding. -/

/-- **SND.UNA = SND.MAX = ISS + 1 on the processed row**, from the old row's
SND.MAX <= ISS + 1 (`hsynmax`, `RowReads.synrecv_max`). -/
theorem synRecv_go_una_max {c c' : conn.Conn B E} {sg : arrive.Seg} {b : Bool} (k : SynRecvGoKeep c c' sg b)
    (hui : c.send.una = c.send.iss) (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    c'.send.una = c'.send.max ∧ c'.send.una.val = c.send.iss.val + 1 ∧
      c.send.max.val = c.send.iss.val + 1 := by
  have hgt := k.una_gt
  have hle := k.una_le
  have hkm := congrArg UScalar.val k.max
  have hiu := congrArg UScalar.val hui
  refine ⟨UScalar.eq_of_val_eq (by omega), by omega, by omega⟩

/-- **`retrans_sync` of the processed SYN-RECEIVED row**: nothing is outstanding. -/
theorem synRecv_go_retrans_sync {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    Fld.retrans_sync.holds lwB lwE l nm c' inc' :=
  TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_sync (synRecv_go_una_max k hui hsynmax).1

/-- **`retrans_timer_ge_lastSend` of the processed SYN-RECEIVED row**: nothing is
outstanding. -/
theorem synRecv_go_retrans_timer_ge_lastSend
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l nm c' inc' :=
  TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_timer_ge_lastSend
    (synRecv_go_una_max k hui hsynmax).1

/-- **`last_send_rto` of the processed SYN-RECEIVED row**: the log's SND.UNA is its
SND.NXT (`hsnd'`, the processed row's `snd_sync`, with SND.UNA = SND.MAX), so no
sequence position is outstanding (`outstanding_of_una_eq_nxt`). -/
theorem synRecv_go_last_send_rto {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    (hsnd' : Fld.snd_sync.holds lwB lwE l nm c' inc') :
    Fld.last_send_rto.holds lwB lwE l nm c' inc' := by
  obtain ⟨heq, hu1, -⟩ := synRecv_go_una_max k hui hsynmax
  have hki := congrArg UScalar.val k.iss
  dsimp only [Fld.holds]
  intro hft' _ y t0 r0 hout
  obtain ⟨-, sUna, sNxt, -⟩ := hsnd' hft' (by rw [← heq]; omega)
  rw [TcpLayerTopHandshakeSynSentEstLog.outstanding_of_una_eq_nxt
    (by rw [sUna, sNxt, heq])] at hout
  exact absurd hout Bool.false_ne_true

/-- **`karn_sync` of the processed SYN-RECEIVED row**: SND.UNA = SND.MAX after the ACK
(`synRecv_go_una_max`), so the second clause has no octet to read, and the marker is off:
one active after the ACK was active before and not covered (`hkarn`, from
`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_advancing_karn_spec` through
`synRecv_go_tail_rows`), but the old row's marker ends at most at SND.MAX = ISS + 1
(`RowMatchesInc.karn_sync`, `RowReads.synrecv_max`), which the ACK covers. -/
theorem synRecv_go_karn_sync {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc inc' : Inc Msg}
    {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hkarn : c'.karn.active = true → c.karn.active = true ∧ c'.send.una.val < c.karn.seq.val) :
    Fld.karn_sync.holds lwB lwE l' nm' c' inc' := by
  obtain ⟨heq, hu1, hmax1⟩ := synRecv_go_una_max k hui hsynmax
  have hoff : c'.karn.active = false := by
    cases h : c'.karn.active
    · rfl
    · obtain ⟨act0, hlt⟩ := hkarn h
      obtain ⟨-, hle, -⟩ := (hm.karn_sync hft).1 act0
      omega
  have hmu := congrArg UScalar.val heq
  dsimp only [Fld.holds]
  intro _
  refine ⟨fun h => ?_, fun _ _ => ?_, fun h => ?_⟩
  · rw [hoff] at h; cases h
  · intro i s n _ _ _ _ y hy1 hy2 _
    omega
  · rw [hoff] at h; cases h

#print axioms synRecv_go_karn_sync

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc) in
/-- **`sent_before` of the processed SYN-RECEIVED row** against the record's new
last log. After the ACK the text starts at ISS + 1 = SND.MAX
(`synRecv_go_una_max`), so no position of the send buffer was sent: the
arrival and its `cwndReduced` reactions keep `sentBefore` on the new range
(`TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range`, on the send
stream of the endpoint trace `htr`); within half the sequence space of the old
SND.UNA the old row's `sent_before` reads it, beyond it nothing was sent
(`TcpLayerTopDataProcSnd.sentBefore_false_beyond_half`). `hlen` is the send
buffer kept (the ACK covers only our SYN: `synRecv_go_send_len`). -/
theorem synRecv_go_sent_before {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hui : c.send.una = c.send.iss) (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hes : ∀ e ∈ es, ReactEntry e)
    (hlen : c'.send_buffer.len.val = c.send_buffer.len.val)
    (hsnd' : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  obtain ⟨heq, hu1, hmax1⟩ := synRecv_go_una_max k hui hsynmax
  have hki := congrArg UScalar.val k.iss
  have hkm := congrArg UScalar.val k.max
  have hiu := congrArg UScalar.val hui
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hss := hm.snd_sync hft hiss_max
  dsimp only at hss
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hss
    cases hss.1
  have hws := cwndOnly_proj hes
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hs' := hsnd' hft' (by rw [hkm, hki]; exact hiss_max)
  have hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have h := hs'.2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (UInt32.ofNat y)) _ _ hws
  have hts' : textStart c' = c.send.iss.val + 1 := by unfold textStart; omega
  have hts : textStart c = c.send.iss.val + 1 := by unfold textStart; omega
  rw [hts'] at hlo hhi
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val hss.2.1 hnew (by omega) (by omega) y
      (by omega) hhi2, decide_eq_false (show ¬ y < c'.send.max.val by omega)]
  by_cases old : y < c.send.una.val + 2147483648
  · rw [hm.sent_before hft y (by rw [hts]; exact hlo)
      (Nat.lt_min.mpr ⟨by rw [hts]; omega, old⟩)]
    exact decide_eq_false (by omega)
  · exact TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream
      hss.2.1 (by omega) (by omega)

#print axioms synRecv_go_una_max
#print axioms synRecv_go_retrans_sync
#print axioms synRecv_go_retrans_timer_ge_lastSend
#print axioms synRecv_go_last_send_rto
#print axioms synRecv_go_sent_before

end Recv


/-! ## The match of the processed row -/

section Named

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The fields of `RowMatchesInc` of the processed SYN-RECEIVED row that are
still named: the owed replies, the RTO (`TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync`
proves it for a reaction whose first entry is the run's own RTT sample), and the
congestion and ECN fields. -/
structure SynRecvGoOpenFields (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  owed_sync : Fld.owed_sync.holds lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds lwB lwE l nm row inc
  cong_sync : Fld.cong_sync.holds lwB lwE l nm row inc
  cubic_sync : Fld.cubic_sync.holds lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds lwB lwE l nm row inc
  /-- the RTO estimate of the processed row (`ProcOut.rto_est`) -/
  rto_est : TcpLayerTopRowRecovery.RtoEst row inc

end Named

section Match

variable {B E : Type}

open TcpLayerTopFrame (Part rowMatchesInc_step)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- Every row part: the processed SYN-RECEIVED row is checked field by field. -/
def synRecvGoChanged : List Part :=
  [.state, .ends, .bound, .now, .opened, .reopenFromTw, .agreed, .offerTs, .ecnEnabled, .ecnState,
    .sendIss, .sendUna, .sendNext, .sendMax, .sendWindow, .sendWl, .sendMaxWindow, .sendFin,
    .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin, .recvBuffer, .recvEarly, .recvUrgent,
    .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin, .sendColdTs, .sendColdLoss,
    .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed, .nagle, .ccAlgorithm,
    .retransLimits, .retransState, .userTimeoutMs, .keepAliveMs, .reportsEnabled, .tos, .hopLimit,
    .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .idle, .lastHeard,
    .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .settingsRead,
    .crossing]

/-- **`RowMatchesInc` of the processed SYN-RECEIVED row** against the record's
new last log `procInc inc (.received x m :: es)`, for any call log `l ++ r`,
by `TcpLayerTopFrame.rowMatchesInc_step`: `snd_sync` (`synRecv_go_snd_sync`),
the log-observer fields (`synRecv_go_log_fields`), the receive-side fields
(`synRecv_go_recv_fields`), `settings_reads` (`synRecv_go_settings_reads`),
`early_above_next` and `kept_fin_backed` (`synRecv_go_early_fields`),
`written_eq` and `send_buf_bytes` (`synRecv_go_send_fields`), `ts_sync`
(`synRecv_go_ts_sync`, on the old row's `SynRecvEnv`), `ack_allowance_sync`
and `ack_timer_unacked` (`synRecv_go_ack_fields`), `rx_urgent_sync` and
`rx_urgent_floor` (`synRecv_go_urgent_fields`), `urgent_sync`
(`synRecv_go_urgent_sync` on the old log's endpoint trace `htr`), the fields
of nothing outstanding after the ACK (`sent_before`, `retrans_sync`,
`retrans_timer_ge_lastSend`, `last_send_rto`; SND.MAX <= ISS + 1 is the old row's
`RowReads.synrecv_max`, `hreads`), `alive_sync` (`synRecv_go_alive_sync`, on the
old row's `RowReads`), `no_pending_obl` from the step's endpoint trace (`hnpo`,
`synRecv_go_no_pending_obl`), and the fields `SynRecvGoOpenFields` names. `hph`, `hui` and `hfin0` are the old row's
`SynRecvEnv.phase`, `una_iss` and `fin`; `hshift` the send shift in force;
`hsmb` the old row's
`RowsInv.send_max_le_buf`; the receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_rowMatchesInc {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {nm : Nat} {l r : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hreads : TcpLayerTopRowReads.RowReads c inc)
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
    (htsv : x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c')
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    -- no endpoint obligation pending after the arrival and its reactions
    (hnpo : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened)
    -- the fields still named
    (named : SynRecvGoOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) nm c'
      (procInc inc (.received x m :: es))) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ r) nm c' (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hsynmax : c.send.max.val ≤ c.send.iss.val + 1 := hreads.synrecv_max hst
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hsnd := synRecv_go_snd_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm hui hshift hlo hwnd hruns
    hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hes
  have hest1 := synRecv_go_established k hph hui hsynx hes hsnd
  obtain ⟨-, hrcv, hbuf, hearly⟩ := synRecv_go_recv_fields (l' := l ++ r) (nm' := nm) (m := m)
    state wf hm hph hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata
    hact hacc hnxt hrwnd hq hes hest1
  have logf := synRecv_go_log_fields k hm hst hph hui hfin0 hrfin hact
    (hverd.imp (fun h => hacc.trans h) (fun h => hacc.trans h.1)) hsynx
    (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hseg.window) hes
    hsnd hrcv hwire
  have hsr := synRecv_go_settings_reads (l' := l ++ r) (nm' := nm) (x := x) (m := m) k hm hes
  obtain ⟨hearlyA, hkept, hefin⟩ := synRecv_go_early_fields (l' := l ++ r) (nm' := nm)
    (inc' := procInc inc (.received x m :: es)) state wf hlo hwnd hruns hroom hnot hseg hrst hsyn
    hack hverd hrfin hnoKept
    ((hm.early_fin_below_edge (by rw [hst]; trivial) hrfin).imp id And.right) hbytes hgo hrun
  have hts := synRecv_go_ts_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm env hlo hwnd hruns
    hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact htsv hinv hinw
    hxt hes
  obtain ⟨hallow, hackunack⟩ := synRecv_go_ack_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m)
    state wf hm hfin0 hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes
    hgo hrun hact hes
  obtain ⟨hrxurg, hrxfloor⟩ := synRecv_go_urgent_fields (l' := l ++ r) (nm' := nm) (m := m)
    state wf hm hph hfin0 hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept
    hbytes hgo hrun hxseg hurgp hact hnxt hes hest1
  obtain ⟨hwritten, hsendbuf⟩ := synRecv_go_send_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m)
    state wf hm hui hfin0 hsmb hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept
    hbytes hgo hrun hes
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss; have := congrArg UScalar.val hui
    exact ⟨by omega, k.una_le⟩
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, hu1, -⟩ := synRecv_go_una_max k hui hsynmax
  have hlen := synRecv_go_send_len state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack
    hverd hrfin hnoKept hbytes hgo hrun (by unfold textStart; omega)
  have hsent := synRecv_go_sent_before (l' := l ++ r) (nm' := nm) (x := x) (m := m) htr hm hft hui
    hsynmax k hes hlen hsnd
  obtain ⟨hurg, huact⟩ := synRecv_go_cold_urgent state wf hfin0 hlo hwnd hruns hroom hnot hseg hrst
    hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  have hurgent := synRecv_go_urgent_sync (l' := l ++ r) (nm' := nm) htr hm hft hfin0 hui hsmb
    env.send_span k hes hsnd hurg huact
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, r_karn, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have hkarn := synRecv_go_karn_sync (l' := l ++ r) (nm' := nm)
    (inc' := procInc inc (.received x m :: es)) k hui hsynmax hm hft r_karn
  have halive := synRecv_go_alive_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm hreads hui
    hfin0 hshift hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg
    hact hxt hes
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := k.probe_at
  refine rowMatchesInc_step hm synRecvGoChanged
    (by
      intro p hp
      cases p <;> try exact (hp (by decide)).elim
      case repair => exact k.repair
      case probeAt => exact hProbeAt) ⟨rfl, rfl⟩
    [] (fun _ h => absurd h List.not_mem_nil) [] (fun _ h => absurd h List.not_mem_nil)
    true (fun _ => hacked) ?_
  intro f _
  cases f with
  | probe_at_sync =>
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inr state)
    exact TcpLayerTopFrame.probeAt_far (hProbeAt.trans hfar)
  | in_names => exact logf.in_names
  | not_ended => exact logf.not_ended
  | not_awaiting_rst => exact logf.not_awaiting_rst
  | not_pending_abort => exact logf.not_pending_abort
  | no_abort_call => exact logf.no_abort_call
  | no_owed_rst => exact logf.no_owed_rst
  | no_pending_obl => exact synRecv_go_no_pending_obl hnpo
  | sent_le_now => exact logf.sent_le_now
  | pair_eq => exact logf.pair_eq
  | phase_eq => exact logf.phase_eq
  | listening_eq => exact logf.listening_eq
  | listen_sync => exact logf.listen_sync
  | syn_sent_syns => exact logf.syn_sent_syns
  | syn_recv_passive => exact logf.syn_recv_passive
  | syn_recv_reopened => exact logf.syn_recv_reopened
  | syn_recv_not_resumed => exact logf.syn_recv_not_resumed
  | syn_recv_listen_carried => exact logf.syn_recv_listen_carried
  | agreed_scaling_sync => exact logf.agreed_scaling_sync
  | agreed_sack_sync => exact logf.agreed_sack_sync
  | repair_sack_sync => exact logf.repair_sack_sync
  | live_sync => exact logf.live_sync
  | state_sync => exact logf.state_sync
  | fin_called_iff => exact logf.fin_called_iff
  | fin_in_closing => exact logf.fin_in_closing
  | fin_sent_iff => exact logf.fin_sent_iff
  | snd_sync => exact hsnd
  | unsent_syn_no_syns => exact logf.unsent_syn_no_syns
  | rcv_sync => exact hrcv
  | rx_ack_window_sync => exact logf.rx_ack_window_sync
  | rx_urgent_sync => exact hrxurg
  | agreed_sync => exact logf.agreed_sync
  | our_syns_ws => exact logf.our_syns_ws
  | ts_sync => exact hts
  | settings_sync => exact logf.settings_sync
  | cong_sync => exact named.cong_sync
  | cubic_sync => exact named.cubic_sync
  | ecn_sync => exact named.ecn_sync
  | owed_sync => exact named.owed_sync
  | receive_mss_ok => exact logf.receive_mss_ok
  | path_room => exact logf.path_room
  | syn_unacked_no_text => exact logf.syn_unacked_no_text
  | early_fin_below_edge => exact hefin
  | syn_unacked_fin_sent => exact logf.syn_unacked_fin_sent
  | syn_unacked_syn_acks => exact logf.syn_unacked_syn_acks
  | syn_ack_peer_sync => exact logf.syn_ack_peer_sync
  | ecn_setup_syn_ack => exact logf.ecn_setup_syn_ack
  | urgent_sync => exact hurgent
  | alive_sync => exact halive
  | ack_allowance_sync => exact hallow
  | ack_owed_read => exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc inc x m es hes
  | ack_timer_unacked => exact hackunack
  | syn_probe_unanswered => exact logf.syn_probe_unanswered
  | tw_una_max => exact logf.tw_una_max
  | tw_retransmit_clear => exact logf.tw_retransmit_clear
  | settings_reads => exact hsr
  | retrans_sync => exact synRecv_go_retrans_sync k hui hsynmax
  | rto_sync => exact named.rto_sync
  | retrans_timer_ge_lastSend => exact synRecv_go_retrans_timer_ge_lastSend k hui hsynmax
  | last_send_rto => exact synRecv_go_last_send_rto k hui hsynmax hsnd
  | karn_sync => exact hkarn
  | sent_before => exact hsent
  | written_eq => exact hwritten
  | send_buf_bytes => exact hsendbuf
  | recv_buf_bytes => exact hbuf
  | recv_early_bytes => exact hearly
  | early_above_next => exact hearlyA
  | kept_fin_backed => exact hkept
  | rx_urgent_floor => exact hrxfloor
  | crossing_offers => exact logf.crossing_offers
  | syn_ack_ts_stamps => exact logf.syn_ack_ts_stamps
  | syn_sent_edge => exact logf.syn_sent_edge
  | syn_ack_ts_offer => exact logf.syn_ack_ts_offer
  | unacked_rx_le =>
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    -- (`synRecv_go_tail_rows`); the reaction events are no arrivals
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, t_nx, -, t_ed, -⟩ :=
      synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0)
        hverd hrfin hnoKept hbytes hgo hrun
    have hnss' : c'.state ≠ .SynSent := by
      rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hft0 : HasFourTuple c.state := by rw [hst]; trivial
    have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    have hproto := TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
    show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (procInc inc (.received x m :: es)).proto
    refine unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft0) (fun h => absurd h hnss')
      (fun _ => ⟨rfl, t_nx, Nat.le_of_eq (by rw [t_ed])⟩) x (proj es) hproto
      (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
      (fun _ => by
        rw [t_ed]
        have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
        omega)
    intro hft' _
    obtain ⟨rs', h1, h2, -⟩ := hrcv hft' hnss'
    rw [hproto] at h1
    exact ⟨rs', h1, h2⟩
  | syn_recv_crossing_offer =>
    exact Fld.off_holds .syn_recv_crossing_offer
      (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl)
  | stream_closed =>
    -- before the arrival the log was never established, so it holds no congestion state
    -- (`CongestionRecordsOk`); the reaction logs at most its first congestion record
    have hnest : established inc.agreed inc.proto = false := by
      cases h : established inc.agreed inc.proto
      · rfl
      · rw [phase_synchronized_of_established h] at hph; cases hph
    have hnoCong := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest
    have hft0 : HasFourTuple c.state := by rw [hst]; trivial
    have htw0 : twLive inc.agreed (proj (entries inc.log)) = false := by
      have h := (hm.state_sync hft0).1
      rw [hst] at h
      show (timeWait inc.agreed inc.proto && _) = false
      rw [h]; rfl
    show StreamClosed _ _ (entries (procInc inc (.received x m :: es)).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact StreamClosed.noCong_rx hnoCong htw0
      (by rw [TcpLayerTopStreamClosed.established_agreed _ inc.agreed]; exact hnest) (fun e he => by
      rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inl ⟨t, c, rfl⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩) hone

#print axioms synRecv_go_rowMatchesInc

end Match

/-! ## `ProcRowOk` of the processed row -/

section Proc

variable {M B E Rw Ow : Type}

/-- **`slot_wf` of the processed SYN-RECEIVED row**, as `ProcRowOk` states it: the
slot rows the run leaves (`synRecv_go_tail_rows`), the old row's slot rows for what
the run keeps (ISS, SND.MAX, the shifts, IRS, the receive edge, the RTT
configuration, the buffer sizes), SND.UNA = ISS + 1 after the ACK, no FIN sent
(`hfin0`), the timer and clock rows (`TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses`,
given as `t_*`) and the row's match (`hrm`). -/
theorem synRecv_go_slot_wf {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc' : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the timer and clock rows
    (t_kam : c'.keep_alive_ms = seq.FAR ∨
      (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (t_utm : c'.user_timeout_ms = seq.FAR ∨
      (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (t_iff : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR))
    (t_rlo : 1000 ≤ c'.rtt.rto.val) (t_rhi : c'.rtt.rto.val ≤ 60000)
    (t_kaf : c'.keep_alive_from.val ≤ c'.now.val) (t_us : c'.retrans.una_since.val ≤ c'.now.val)
    (t_os : c'.outstanding_since.val ≤ c'.now.val) (t_lh : c'.last_heard.val ≤ c'.now.val)
    (t_ps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm' c' inc') :
    RingWf (bufLaw laws) c'.recv_buffer ∧
    RingWf (bufLaw laws) c'.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
    c'.ack_delay_ms.val ≤ 200 ∧
    c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
    (c'.keep_alive_ms = seq.FAR ∨
      (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨
      (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔
      (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    (c'.state = .Closed →
      c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      c'.timers.wake = seq.FAR ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (c'.state = .Listen →
      c'.timers.wake = seq.FAR ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
      c'.generation.val > 0) ∧
    (HasFourTuple c'.state →
      seq.CYCLE.val ≤ c'.send.iss.val ∧
      c'.send.iss.val ≤ c'.send.una.val ∧
      c'.send.una.val ≤ c'.send.next.val ∧
      c'.send.next.val ≤ c'.send.max.val ∧
      c'.send.max.val < seq.LIMIT.val ∧
      (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
      c'.send.window.val ≤ 1073741824 ∧
      c'.send.max_window.val ≤ 1073725440 ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ c'.recv.irs.val ∧
      c'.recv.irs.val ≤ c'.recv.next.val ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
      c'.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
      c'.keep_alive_from.val ≤ c'.now.val ∧
      c'.retrans.una_since.val ≤ c'.now.val ∧
      c'.outstanding_since.val ≤ c'.now.val ∧
      c'.last_heard.val ≤ c'.now.val ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
        (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
      (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
        c'.generation.val > 0) := by
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, r_rring, r_sring, r_rlen, r_slen, r_elen, r_klen, r_board, r_runs, r_ad, r_ch,
    r_irs, r_nmono, r_nedge, r_edge, r_room, r_un, r_nm, r_win, r_mw, r_rcfg, r_rtt, r_tx, r_cong,
    -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, -, w_rc, w_sc, w_ec, w_kc, -, -, w_ad, w_ch, -, -, -, -, -, w_four⟩ := wf0
  have hft : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  obtain ⟨o_ci, -, -, -, o_ml, o_span, -, -, o_ss, o_rs, o_cirs, o_in, -, o_ew, o_es, o_el,
    o_rv, -, -, -, -, -, -, -, -, -, -, -, -, ⟨_, _, _, o_gen⟩⟩ := w_four hft
  have hncl' : c'.state ≠ .Closed := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hiu := congrArg UScalar.val hui
  have hki := congrArg UScalar.val k.iss
  have hkm := congrArg UScalar.val k.max
  have hgt := k.una_gt
  have hnofin : ∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0) := by
    intro at' hs
    rw [k.fin] at hs
    rcases hfin0 with h | h <;> rw [h] at hs <;> cases hs
  refine ⟨r_rring, r_sring, by rw [r_rlen]; exact w_rc, by rw [r_slen]; exact w_sc,
    by rw [r_elen]; exact w_ec, by rw [r_klen]; exact w_kc, r_board, r_runs,
    by rw [r_ad]; exact w_ad, by rw [r_ch, k.settings]; exact w_ch, t_kam, t_utm, t_iff,
    fun h => absurd h hncl', fun h => absurd h hnl', fun _ => ?_⟩
  have hfrk : finRoom c'.send.fin = finRoom c.send.fin := by rw [k.fin]
  have hceil : sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val := by
    have hse := o_span.2
    rw [isnRoom_congr k.isn]
    have hl := synRecv_go_send_len state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hverd hrfin
      hnoKept hbytes hgo hrun (by
        have := k.una_le; have := congrArg UScalar.val k.max
        unfold textStart; omega)
    have hule := k.una_le
    unfold sendEnd textStart at hse ⊢
    rw [k.fin, k.iss]
    rcases hfin0 with h | h <;> rw [h] at hse ⊢ <;> dsimp only at hse ⊢ <;> omega
  refine ⟨by rw [k.iss]; exact o_ci, by omega, r_un, r_nm, by rw [k.max]; exact o_ml,
    ⟨by have := o_span.1; omega, hceil⟩,
    r_win, r_mw, by rw [k.agreed]; exact o_ss, by rw [k.agreed]; exact o_rs,
    by rw [r_irs]; exact o_cirs, by rw [r_irs]; omega, r_nedge,
    by rw [r_edge]; omega, by rw [r_edge, k.agreed]; omega, by rw [r_edge]; exact o_el,
    by rw [r_rcfg]; exact o_rv, r_rtt, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, r_tx, r_cong,
    hnofin, r_room, t_ps, hrm, by rw [k.generation]; exact o_gen⟩

#print axioms synRecv_go_slot_wf

open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- A burst logs at most one congestion record (`burstEs`). -/
theorem burstEs_one_cong (t : Nat) (r u : Option Nat) (oc : Option CongestionVars) (red : Bool) :
    ∀ i t1 c1, (TcpLayerTopDataGeneralGoAdvReact.burstEs t r u oc red ++ [])[i]? =
        some (.congestion t1 c1) →
      ∀ e ∈ (TcpLayerTopDataGeneralGoAdvReact.burstEs t r u oc red ++ []).take i,
        ∀ t' c', e ≠ .congestion t' c' := by
  intro i t1 c1 hi e he t' c' heq
  subst heq
  cases r <;> cases u <;> cases oc <;> cases red <;>
    simp only [TcpLayerTopDataGeneralGoAdvReact.burstEs, TcpLayerTopDataProcBurst.optEntry,
      TcpLayerTopDataProcBurst.optCwnd, List.append_nil, List.nil_append, List.cons_append,
      Bool.false_eq_true, ↓reduceIte] at hi he <;>
    (rcases i with _ | _ | _ | _ | i) <;> simp at hi he

/-- **`ProcRowOk` of the processed SYN-RECEIVED row** against the call log
`l ++ procEv .. :: rest` and the record's new last log: the row's match
(`synRecv_go_rowMatchesInc`, on the old log's endpoint trace `htr` and the
old row's `RowReads`, `old_reads`), the row clauses
(`TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_row_clauses`), the timer clauses
(`TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses`, with the RTT
configuration from `old_cfg`, `NotBeforeInv.rtt_min_floor`), `gen_mono`
(`TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_gen_mono`), `time_wait_exact`
(the row is ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2), and the delayed-ACK
deadlines (`synRecv_go_ack_armed` on the old row's `DueInv.ack_deadline_armed`,
`old_armed`, carried over the reaction by `ack_armed_react`). The slot rows come from `synRecv_go_slot_wf` and
`synRecv_go_tail_rows` (the cold mask, unsent octets raise `owes`, which with
nothing outstanding gives `zwp_armed` and `unsent_progress`); no endpoint
obligation is pending (`hnpo`, the step's endpoint trace:
`TcpLayerTopHandshakeSynRecvGoStep.go_no_pending_synRecv`), so no report need be pulled; the
replies owed after the arrival are owed before it (`synRecv_go_owed_ne`), so the
old row's `DueInv.owed_conn_replies` (`old_owed`) carries over. The old row `c`
(the slot's row with its clock step) meets the clauses given as `old_*`, against
the host clock `clk`, at most the new one. -/
theorem synRecv_go_procRowOk
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l rest : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)} {at_ : Usize}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {s' : Tcp M B E Rw Ow} {clk : U64}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l (slotRecordId at_ c) c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    -- the old row's clauses
    (old_smb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (old_reads : TcpLayerTopRowReads.RowReads c inc)
    (old_gen : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l) →
      g.val ≤ c.generation.val)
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
    (old_persist_floor : c.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c.timers.persist.val)
    (old_persist_wake : PersistWake clk c)
    (old_tw_only : c.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = false)
    (old_idle : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off →
        c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧
        c.keep_alive_owed = conn.KeepAlive.No))
    (old_wake : c.timers.wake.val =
      min c.timers.retransmit.val
        (min c.timers.ack.val (min c.timers.time_wait.val
          (min c.timers.persist.val c.timers.idle.val))))
    (old_kam : c.keep_alive_ms = seq.FAR ∨
      (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (old_utm : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (old_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (old_kaf : c.keep_alive_from.val ≤ c.now.val)
    (old_us : c.retrans.una_since.val ≤ c.now.val)
    (old_os : c.outstanding_since.val ≤ c.now.val)
    (old_lh : c.last_heard.val ≤ c.now.val)
    (old_ps : c.retrans.probe_since = seq.FAR ∨ c.retrans.probe_since.val ≤ c.now.val)
    (old_owed : TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred c)
    (old_armed : TcpLayerTopCloseArriveClosingGoMatch.AckArmed c inc.agreed inc.proto l
      (slotRecordId at_ c) clk.val)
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
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log and the call log after it
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (htsv : x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c')
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e))
    (hclk : clk.val ≤ s'.clock.val)
    -- no endpoint obligation pending after the arrival and its reactions
    (hnpo : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened)
    -- the fields still named
    (fields : SynRecvGoOpenFields (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c') c'
      (procInc inc (.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock) :
    ProcRowOk mem laws config key s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) at_ c'
      (procInc inc (.received x m :: es)) := by
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  have hid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId
    rw [k.generation]
  have hrm : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c') c'
      (procInc inc (.received x m :: es)) := by
    rw [hid] at fields ⊢
    exact synRecv_go_rowMatchesInc htr state wf hm env hph hui hfin0 hshift old_smb old_reads
      hlo hwnd hruns hroom
      hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt
      hrwnd hq htsv hinv hinw hxt hurgp hes hone hwire hnpo fields
  obtain ⟨-, -, -, -, r_reset, r_close, r_estfin, -, r_shift, r_r2, r_syn, r_ts, r_rs, r_pre, r_cfg,
    r_syn_due, r_reset_owes⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_row_clauses (key := key) state wf hui old_reset
      old_close old_shift old_r2 old_ts old_rs old_cfg hlo hwnd hruns hroom hnot hseg hrst hsyn hack
      (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨t_rto, t_persist, t_wake_p, t_tw, t_utv, t_idle_pos, t_idle_exact, t_wake, t_from_tw,
    t_kam, t_utm, t_iff, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, t_ps⟩ :=
    TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses (clk' := s'.clock) state wf
      old_persist_floor old_persist_wake old_tw_only old_idle old_wake old_kam old_utm old_iff
      old_kaf old_us old_os old_lh old_ps hlo hwnd hruns hroom hnot hseg hrst hsyn hack
      (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun old_cfg.2 hclk
  have hntw : c'.state ≠ .TimeWait := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨heq, hu1, -⟩ := synRecv_go_una_max k hui (old_reads.synrecv_max state)
  have hki := congrArg UScalar.val k.iss
  -- nothing outstanding after the ACK: SND.MAX = ISS + 1 is the text start
  have hsmb' : c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have hm0 : (match c'.send.fin with
        | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) = 0 := by
      rw [k.fin]; rcases hfin0 with h | h <;> rw [h]
    have hmu := congrArg UScalar.val heq
    rw [hm0]; unfold textStart; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfinOwes, outsideOwes, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨r_cms, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r_un, r_nm, -, -, -, -, -, -, r_owes,
    r_ready, -, -, -, -, -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  -- the delayed-ACK deadlines: the arrival's, carried over the reaction
  have harm := (synRecv_go_ack_armed (l0 := l) (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (clock' := s'.clock.val) (m := m) state wf hm env hph hui hfin0 hshift hlo hwnd hruns hroom hnot hseg hrst
    hsyn hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt hrwnd hq hxt
    old_armed).1
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have hreact := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react (row := c')
    (clock := s'.clock.val) (l0 := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (nm := slotRecordId at_ c)
    (inc := inc) (x := x) (m := m) hes (fun _ h => h) (by rw [hp0]; exact harm)
  have hnxt_eq : c'.send.next.val = c'.send.una.val := by
    have := congrArg UScalar.val heq; omega
  have hbuffered : 0 < c'.send_buffer.len.val → c'.owes = true := fun h => r_owes (by omega)
  exact
    { gen_mono := TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_gen_mono old_gen k.generation hrest
      cold_mask_sound := r_cms
      live_no_reset := r_reset
      live_no_close_report := r_close
      est_fin_none := r_estfin
      est_recv_fin := fun est => by
        cases h : c'.recv.fin
        · rfl
        · exfalso
          rcases k.recv_fin.mp h with closed | closed <;> rw [est] at closed <;>
            cases closed
      rx_shift_eq := r_shift
      retrans_limits_wf := r_r2
      syn_una_iss_sync := r_syn
      ts_offset_sync := r_ts
      receive_shift_sync := r_rs
      pre_sync_clean := r_pre
      send_max_le_buf := fun _ => hsmb'
      slot_wf := synRecv_go_slot_wf state wf hui hfin0 (old_reads.synrecv_max state) hlo hwnd hruns hroom hnot hseg hrst
        hsyn hack hverd hrfin hnoKept hbytes hgo hrun t_kam t_utm t_iff t_rlo t_rhi t_kaf t_us t_os
        t_lh t_ps hrm
      rto_floor := t_rto
      persist_floor := t_persist
      persist_at_una := t_wake_p
      time_wait_exact := fun h => absurd h hntw
      time_wait_only := t_tw
      user_timeout_valid := t_utv
      idle_positive_and_eligible := t_idle_pos
      idle_deadlines_exact := t_idle_exact
      rtt_min_floor := r_cfg
      timers_wake_eq := t_wake
      owed_conn_replies := fun hne => by
        have hverd0 := hverd
        rcases hverd0 with h0 | ⟨h0, -, -⟩
        · exact r_ready (old_owed (synRecv_go_owed_ne hph hact (hacc.trans h0) hes hne))
        · have hmiss : rxMissing c seg = false := by
            cases h1 : rxMissing c seg
            · rfl
            · simp [rxVerd, h1] at h0
          have hrej : rxPawsRej c seg = false := by
            cases h1 : rxPawsRej c seg
            · rfl
            · simp [rxVerd, hmiss, h1] at h0
          have hout : rxInWin c seg = false := by
            cases h1 : rxInWin c seg
            · rfl
            · simp [rxVerd, hmiss, hrej, h1] at h0
          exact Or.inl (outsideOwes hout).2
      active_open_syn_due := fun state next => Or.inl (r_syn_due state next)
      ack_deadline_armed := by rw [hid]; exact hreact
      unacked_rto_armed := fun t0 h => by
        rw [TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrm hft' (by omega) heq] at h
        cases h
      unacked_retransmit_armed := fun hlt => absurd hlt (by have := congrArg UScalar.val heq; omega)
      zwp_armed := fun _ _ buffered =>
        ⟨fun _ => Or.inl (Or.inl (hbuffered buffered)), fun hlt => by omega⟩
      fin_queued_progress := fun hq => Or.inl (Or.inl (hfinOwes (by rw [hq]; intro h; cases h)))
      fin_queued_ready := fun hq _ _ _ => Or.inl (hfinOwes (by rw [hq]; intro h; cases h))
      unsent_progress := fun _ _ buffered _ => Or.inl (Or.inl (hbuffered buffered))
      pending_reset_tracked := r_reset_owes
      pending_report_pullable := fun h => absurd
        (synRecv_go_no_pending_obl (lwB := bufLaw laws) (lwE := runsLaw laws)
          (l := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (nm := slotRecordId at_ c')
          (row := c') hnpo) h
      from_tw_clear := t_from_tw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases k.live_state with h0 | h0 | h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }

#print axioms synRecv_go_procRowOk

end Proc

end TcpLayerTopHandshakeSynRecvGoMatch
