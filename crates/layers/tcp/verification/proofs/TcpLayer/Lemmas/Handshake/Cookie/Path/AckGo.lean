import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.SeatedGate

/-!
# The ACK check on the row a cookie confirmation seats

RFC 4987 §3.6 seats the connection a cookie stood for on a row in LISTEN
(`TcpLayerCookieSeated.seated_row`): SYN-RECEIVED, ISS = SEG.ACK-1,
SND.UNA = ISS, SND.NXT = SND.MAX = ISS+1, IRS = SEG.SEQ-1, RCV.NXT = SEG.SEQ,
RCV.WND = 0, no Timestamps. The same call then gives the row the
confirmation itself, as SYN-RECEIVED takes an ACK (RFC 9293 §3.10.7.4):

* first check: with RCV.WND = 0 "special allowance should be made to accept
  valid ACKs"; SEG.SEQ = RCV.NXT, so the segment is acceptable when it has
  no text and no FIN, and let through by the allowance otherwise
  (`TcpLayerTopHandshakeSynRecvGoTail.GoVerdict`); no Timestamps, so no PAWS;
* fifth check, SYN-RECEIVED: "If SND.UNA < SEG.ACK =< SND.NXT, then enter
  ESTABLISHED state and continue processing": SEG.ACK = SND.NXT = ISS+1, the
  ACK check answers `Go`.

`seated_ack_go`: these facts in the form `SynRecvGoStep` and
`synRecv_go_procRowOk` take them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {M Bf Rn Rw Ow : Type}

/-- `accept_ack` answers on the row a SYN-RECEIVED row enters with an
advancing ACK. -/
theorem accept_ack_synAcked_total
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces}
    (c : conn.Conn Bf Rn) (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (w mw wl1 ack : U64) (cm : U8)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (mask : ColdMaskSound (synAckedRow c w mw wl1 ack cm)) :
    ∃ step next, arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (synAckedRow c w mw wl1 ack cm) seg sack sackLen ack =
        ok (step, next) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  have hConnected := wf.connected
  let sendRing := wf.send_wf (LetGo.not_of_state state)
  let board := wf.sack_board
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step, next, run, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened seg sack sackLen ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing (FlightSlotWf.planning (row := opened) wf.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  exact ⟨step, next, run⟩

/-- **The ACK check on the seated row.** For the row `c` that
`open_cookie_listener` seats for the confirmation `sg` (the fields of
`OpenCookieListenerRun.seated`, standalone MSS: `mtu = 0`; `hc` names it),
well formed in its slot (`wf`), and the segment `seg` that `sg` reads:

* the first check lets it through (`GoVerdict`; no PAWS: no Timestamps);
* the ACK check lifts SEG.ACK to SND.NXT = SND.MAX = ISS+1, past SND.UNA = ISS,
  enters ESTABLISHED (`synAckedRow`) and `accept_ack` there answers `Go`, so
  `arrive_ack_with` answers `Go`. -/
theorem seated_ack_go
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces}
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (acked : peerIsn = core.num.U32.wrapping_sub sg.seq 1#u32)
    {c : conn.Conn Bf Rn} (hc : c = TcpEffect.cookieSynAckSent seatedRow sent now)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {seg : Segment} (hseg : SegRel sg seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) :
    (rxVerd c seg ≠ .rejectSendAck ∧ rxVerd c seg ≠ .dropMissingTs) ∧
    TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg ∧
    (seg.header.flags.rst = false ∧ seg.header.flags.syn = false ∧ seg.header.flags.ack = true) ∧
    ∃ (ack w mw wl1 : U64) (cm : U8) (c2 : conn.Conn Bf Rn),
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
      mw.val = max c.send.max_window.val w.val ∧
      seq.lift_seq c.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (synAckedRow c w mw wl1 ack cm)
        sg sack sackLen ack = ok (.Go, c2) ∧
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2) ∧
      ack = c.send.max := by
  obtain ⟨st0, -, -, -, -, -, -, -, -, -, hiss0, hui0, hnxt0, hmax0, -, -, -, -, -, -, hirs0, hrnxt0,
      hedge0, -, hstamps0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  have st : c.incarnation.state = .SynReceived := by rw [hc]; exact st0
  have hiss : c.send.iss.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 := by rw [hc]; exact hiss0
  have hui : c.send.una = c.send.iss := by rw [hc]; exact hui0
  have hnxt : c.send.next.val = c.send.iss.val + 1 := by rw [hc]; exact hnxt0
  have hmax : c.send.max = c.send.next := by rw [hc]; exact hmax0
  have hirs : c.recv.irs.val = seq.CYCLE.val + (sg.seq.val + 4294967296 - 1) % 4294967296 := by
    rw [hc, hirs0, acked, core.num.U32.wrapping_sub_val_eq]
    have hb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simp [UScalarTy.numBits] at this; exact this
    have h1 : (1#u32).val = 1 := rfl
    have hsz : UScalar.size UScalarTy.U32 = 4294967296 := by simp [U32.size, U32.numBits]
    rw [h1, hsz]
    omega
  have hrnxt : c.recv.next.val = c.recv.irs.val + 1 := by rw [hc]; exact hrnxt0
  have hedge : c.recv.edge = c.recv.next := by rw [hc]; exact hedge0
  have hstamps : c.agreed.stamps = .Off := by rw [hc]; exact hstamps0
  clear st0 hiss0 hui0 hnxt0 hmax0 hirs0 hrnxt0 hedge0 hstamps0 acceptSyn seatIss synAckEnd hc
  obtain ⟨fAck, fSyn, fRst⟩ := TcpLayerCookieTag.ack_only_flags sg.flags bits
  have sAck : seg.header.flags.ack = true := by rw [hseg.flags]; exact fAck
  have sSyn : seg.header.flags.syn = false := by rw [hseg.flags]; exact fSyn
  have sRst : seg.header.flags.rst = false := by rw [hseg.flags]; exact fRst
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from st]; trivial
  have cw := wf.connected connected
  have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hak : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  -- No Timestamps: no PAWS.
  have paws : rxPawsRej c seg = false := by
    simp [rxPawsRej, rxTsOn, hstamps]
  have verd1 : rxVerd c seg ≠ .rejectSendAck := by
    unfold rxVerd; rw [paws]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
  -- SEG.SEQ = RCV.NXT and RCV.WND = 0.
  have seqAt : seg.header.seq = rxRcvNxt c := by
    rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq]
    rw [hrnxt, hirs, hcyc]
    omega
  have wnd0 : rxRcvWnd c = 0 := by
    unfold rxRcvWnd
    rw [hedge]; simp
  have goVerdict : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg := by
    cases inWin : rxInWin c seg
    · exact Or.inr ⟨by simp [rxVerd, paws, inWin], wnd0, Or.inl ⟨seqAt, Or.inl sAck⟩⟩
    · exact Or.inl (by simp [rxVerd, paws, inWin])
  -- The ACK check.
  have unaLt : c.send.una.val < 2 ^ 62 := by
    have h1 := cw.una_le_next; have h2 := cw.next_le_max; have h3 := cw.max_lt_limit
    rw [hlim] at h3; omega
  have nxtLt : c.recv.next.val < 2 ^ 62 := by
    have h1 := cw.next_le_edge; have h2 := cw.edge_lt_limit
    rw [hlim] at h2; omega
  obtain ⟨ack, hack, -, -, advance⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sackLen st unaLt nxtLt cw.send_shift_le
  obtain ⟨ack', hack', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack unaLt)
  obtain rfl : ack = ack' := TcpLayerScoreboard.ok_inj (hack.symm.trans hack')
  have hissv : c.send.iss.val = 4294967296 + (sg.ack.val + 4294967296 - 1) % 4294967296 := by
    rw [hiss, hcyc]
  have huna : c.send.una = c.send.iss := hui
  have hmaxv : c.send.max.val = c.send.iss.val + 1 := by
    rw [hmax]; exact hnxt
  have ackv : ack.val = c.send.iss.val + 1 := by
    rw [hackv, huna, hissv]
    exact lifted_after_iss sg.ack.val hak
  have adv : c.send.una.val < ack.val := by rw [huna, ackv]; omega
  have ackMax : ack.val ≤ c.send.max.val := by rw [ackv, hmaxv]
  have low : c.send.una.val - c.send.max_window.val ≤ ack.val :=
    le_trans (Nat.sub_le _ _) (Nat.le_of_lt adv)
  obtain ⟨w, mw, wl1, cm, hw, hmw, hwl1, hcm, mask, stage⟩ := advance low ackMax adv
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [fSyn]; exact Bool.false_ne_true))] at hw
  obtain ⟨step, c2, run⟩ := accept_ack_synAcked_total c st wf sg sack sackLen w mw wl1 ack cm
    adv ackMax mask
  have go := TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go c st wf sg sack sackLen
    w mw wl1 ack cm adv ackMax mask run
  subst go
  refine ⟨⟨verd1, rxVerd_ne_dropMissingTs c seg⟩, goVerdict, ⟨sRst, sSyn, sAck⟩,
    ack, w, mw, wl1, cm, c2, hack, adv, ackMax, low, hw, hmw, hwl1, hcm, mask, run,
    stage.trans run, UScalar.eq_of_val_eq (by rw [ackv, hmaxv])⟩

end TcpLayerCookieSeatedAck
