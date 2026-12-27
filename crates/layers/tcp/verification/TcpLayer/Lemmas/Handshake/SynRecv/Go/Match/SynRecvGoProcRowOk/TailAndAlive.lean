import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten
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
  have recvRing := wf0.recv_ring
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, maxWindow, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, txOk, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  -- The ACK check: `accept_ack` on the row `synAckedRow` makes.
  obtain ⟨ack0, hlift0, hout, hle0, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack0 := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack0.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack0.val :=
    ackInside.window_low
  have advancing : c.incarnation.send.una.val < ack0.val := by
    by_contra h
    have := hle0 ackInside (by omega)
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
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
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
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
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
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, same7⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run7.symm.trans run'))
  have inRangeFacts := core
  have mask2 := inRangeFacts.cold_mask_sound
  have def2 := inRangeFacts.deferred_mask
  have cong2 := inRangeFacts.congestion_wf
  have rtt2 := inRangeFacts.rtt_bounded
  have rcfg2 := inRangeFacts.rtt_config_kept
  have ring2 := inRangeFacts.send_ring
  have slen2 := inRangeFacts.send_storage_length
  have sack2 := inRangeFacts.sacked_runs
  have klen2 := inRangeFacts.sack_storage_length
  have iss2 := inRangeFacts.iss_kept
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have next2 := inRangeFacts.next_after
  have mw2 := inRangeFacts.max_window_after
  have now2 := inRangeFacts.clock_kept
  have ends2 := inRangeFacts.ends_kept
  have sum2 := inRangeFacts.tx_base_sum_kept
  have len2 := inRangeFacts.tx_max_len_kept
  have idle2 := inRangeFacts.idle_kept
  have ad2 := inRangeFacts.ack_delay_kept
  have pu2 := inRangeFacts.probes_unanswered_kept
  have ch2 := inRangeFacts.challenge_kept
  have afterAck := inRangeFacts.fin_transition
  dsimp only at afterAck
  -- The Karn marker after the ACK: active only if active before and not covered.
  have karnA := TcpLayerTopCloseArriveAckSyncSpec.accept_ack_advancing_karn_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight run' advancing
  have ackOwed2 : c2.ack_owed = c.ack_owed := by
    rcases Bool.eq_false_or_eq_true (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val else opened.send.una.val) > at'.val)
        | _ => false) with done | done
    · rcases openedState with e | f
      · exact ((afterAck.2 done).2.2.2 (by rw [e]; nofun) (by rw [e]; nofun) (by rw [e]; nofun)).2.2.1
      · exact ((afterAck.2 done).1 f).2.2.2.1
    · exact (afterAck.1 done).2.2.1
  have hst2 : c2.state ≠ .Closed := by
    rcases hrow.2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  -- The ACK stage never clears `owes` on the row it leaves open.
  have owes2 : c.owes = true → c2.owes = true := inRangeFacts.owes_kept hst2
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, h5buf, h5early, h5fin,
    keep, -, hst6d, hc6, ⟨nmono6, room6, -, -, -⟩, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst past hack ownFin hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨hc5s, -, -, -, -, -, -, -, h5mask, h5def, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [hrow.1]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have mask5 := h5mask mask2
  have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, h5fin]
    exact hnoKept
  have hskip : ∀ pos : U64, seq.lift_seq c5.recv.next (TcpLayerOldSyn.textSeg sg).seq = ok pos →
      c5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos liftRun
    have hb : c5.recv.next.val < 2 ^ 62 := by rw [h5recv, ← limit]; exact recvLimit
    obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c5.recv.next (TcpLayerOldSyn.textSeg sg).seq hb)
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
      (bufLaw laws) (runsLaw laws) c5 (TcpLayerOldSyn.textSeg sg) bytes
      (by rw [h5st]; exact hrow.2)
      (by rw [h5recv]; exact hrfin) mask5 (by rw [h5buf]; exact recvRing)
      (by rw [h5early, h5recv, h5buf]; exact hruns) (by rw [h5recv]; exact nxtEdge)
      (by rw [h5recv]; exact recvLimit) (by rw [h5recv]; exact edge)
      (TcpLayerOldSyn.textSeg_bytes hbytes) hskip noKept5
      (by rw [TcpLayerOldSyn.textSeg_text]; have := hseg.text_le; omega)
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
  have hprod : TcpEffect.offeredWindow c.agreed.send_shift sg ≤ 1073725440 :=
    (TcpEffect.offeredWindow_le sg shift).trans (by decide)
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
    rw [(TcpLayerOldSyn.settled_shape settled).1]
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
    · exact hc'z.unsent_owes (by rw [hc'] at hlt; exact hlt)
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
        rw [e, owes2 h]; rfl
      · exact hc'z.owes_kept (by rw [hfr, hc5s]; exact owes2 h)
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
    have hc32 : c3 = { c2 with incarnation.last_keep_alive := seq.FAR } := by
      have h := hc3
      rw [TcpLayerHeard.heard_off_eq _ _ _ _ _ _ hoff2] at h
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
          idle_timeout_from := c2.now
          keep_alive_from := c2.now, last_keep_alive := seq.FAR } }
    have hheard : alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now =
        alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst heardRow := by
      exact TcpLayerHeard.heard_on_eq _ _ _ _ _ _ hon2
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
    obtain ⟨act0, hlt⟩ := karnA.2.2 hact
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
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hreads : TcpLayerTopRowReads.SynRecvGoReads c inc)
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
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    r_pa1, r_pa2, r_off, r_on, -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have o_iff := wf.idle_off_iff
  have w_four := wf.connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -, -, o_lh, -⟩ :=
    w_four hft
  have hsnd0 := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m) (es := []) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun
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
    hprobes hheard
    (TcpLayerTopDataGeneralGo.go_forgets_past hseg hrst hack
      (TcpLayerTopHandshakeSynRecvGoTail.go_past hseg past hverd hlo
        ((w_four hft).next_le_edge.trans_lt
          (Nat.lt_of_lt_of_le (w_four hft).edge_lt_limit (Nat.sub_le _ _))) hwnd) hgo hrun)
    hzwp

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
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {clock clock' : Nat}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) c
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
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0)
    hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have h2ack := (synRecv_go_ack_timer state wf hfin0 hgo).1
  have hdelay := wf.ack_delay_le
  have hConnected := wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, h5recv, -, -, -, keep, -, -, -,
    ⟨-, -, -, -, armX⟩, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst past hack (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨hc5s, -, -, -, h5ack, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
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
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, r_ad, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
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
    · exact hc'z.owes ha
  have a6 : c6.ack_owed = true → c'.ack_owed = true := fun h => by
    rcases hfinal with ⟨-, u, -, hc'u⟩ | ⟨-, hc'z⟩
    · rw [hc'u]; exact h
    · exact hc'z.kept h
  have a2 : c.ack_owed = true → c'.ack_owed = true := fun h =>
    a6 (a_owed (by rw [e5owed]; exact h))
  have hdelay' : c5.ack_delay_ms.val ≤ 200 := by
    rw [← a_delay, ← e6.2.2.1, r_ad]; exact hdelay
  have hnow5 : c5.now = c.now := by rw [← a_now, ← e6.2.1, k.now]
  refine ⟨?_, a2⟩
  -- RCV.NXT after the arrival, against the log with it.
  have hnil : ∀ e ∈ ([] : List (Entry Msg)), ReactEntry e := fun _ h => absurd h List.not_mem_nil
  have hsnd0 := synRecv_go_snd_sync (l' := l') (nm' := nm) (m := m) (es := []) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun
    hxseg hact hnil
  have hest1 := synRecv_go_established k hph hui hnil hsnd0
  obtain ⟨-, hrcv', -, -⟩ := synRecv_go_recv_fields (l' := l') (nm' := nm) (m := m) (es := [])
    state wf hm hph hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo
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
    -- An ACK owed by the text stage.
    rcases a_arm with ho | ⟨a_timer, a_moved⟩
    · exact Or.inl ⟨a6 ho, a1 (a6 ho)⟩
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

end Recv

end TcpLayerTopHandshakeSynRecvGoMatch
