import TcpLayerTopHandshakeSynRecvGoFields
import TcpLayerTopCloseArriveClosingGoMatch
import TcpLayerTopDataGeneralGoProcAlive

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
  segment and leaves it); SND.MAX.WND the larger of the old one and SEG.WND.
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
      c2.send.wl1 = pos ∧ c2.send.wl2 = ack ∧ c2.recv_cold = c.recv_cold ∧ c2.recv = c.recv := by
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
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -, -, window⟩ :=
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
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, hmw2, hrecv2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrc2, -⟩ := core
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
    hwin.2.2, hrc2, hrecv2⟩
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
structure SynRecvGoKeep (c c' : conn.Conn B E) (sg : arrive.Seg) : Prop where
  state : c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2
  /-- FIN-WAIT-1 and FIN-WAIT-2 only after a CLOSE queued a FIN (RFC 9293
  section 3.10.4, SYN-RECEIVED STATE). -/
  closed_fin : c'.state ≠ .Established → c.send.fin ≠ .None
  /-- FIN-WAIT-2 only when the ACK covers a FIN we sent. -/
  fw2_sent : c'.state = .FinWait2 → ∃ at' : U64, c.send.fin = .Sent at'
  iss : c'.send.iss = c.send.iss
  max : c'.send.max = c.send.max
  una_gt : c.send.una.val < c'.send.una.val
  una_le : c'.send.una.val ≤ c'.send.max.val
  fin : c'.send.fin = c.send.fin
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
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : rxVerd c seg = .accept)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    SynRecvGoKeep c c' sg := by
  obtain ⟨ack, hsend, hst', h3, hgen', hiss', hmax', huna', hadv, hle⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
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
    apply span.trans_lt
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
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  subst sameNext
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, hagr2, -, -, hnagle2,
    hidle2, -, -, -, -, hopened2, -, -, -, -, hkam2, hutm2, -, -, -, hgen2, htos2, hhop2, -, -, -,
    -, hset2, -, -, -, -, -, -, -, -, -, -, -, hhas2, hlast2, afterAck⟩ := core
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
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  obtain ⟨-, c3, c4, c5, c6, u, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, post, -, hc'⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2
      hrecv2
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTail.pre_text_shape (c2 := c2) (isAcc := true) rfl
      (by rw [hrecv2]; exact recvLimit) hc3 (fun _ => hc4a) (fun h => hc4b (h rfl))
      (fun _ => hc5a) hc5b
  have post' := post
  dsimp only [ArriveTextOpenPost] at post'
  obtain ⟨shape6, -⟩ := post'
  have k : c'.now = c2.now ∧ c'.ends = c2.ends ∧ c'.agreed = c2.agreed ∧ c'.nagle = c2.nagle ∧
      c'.idle = c2.idle ∧ c'.opened = c2.opened ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
      c'.user_timeout_ms = c2.user_timeout_ms ∧ c'.tos = c2.tos ∧ c'.hop_limit = c2.hop_limit ∧
      c'.settings = c2.settings ∧ c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window := by
    rw [hc', shape6, hc5s]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨kNow, kEnds, kAgr, kNagle, kIdle, kOpened, kKam, kUtm, kTos, kHop, kSet, kHas, kLast⟩ := k
  have hclosed : c'.state ≠ .Established → c.send.fin ≠ .None := by
    intro hne hnone
    have hf : opened.state = .FinWait1 := hfin2.2.1 (by rw [← hst']; exact hne)
    change (if TcpLayerTopHandshakeSynRecvClassifyAck.finNone c.incarnation.send.fin then
      conn.State.Established else .FinWait1) = .FinWait1 at hf
    have hn : c.incarnation.send.fin = .None := hnone
    rw [hn] at hf
    simp [TcpLayerTopHandshakeSynRecvClassifyAck.finNone] at hf
  exact
    { state := h3
      closed_fin := hclosed
      fw2_sent := fun h => hfin2.2.2 (by rw [← hst']; exact h)
      iss := hiss', max := hmax', una_gt := by rw [huna']; exact hadv
      una_le := by rw [huna', hmax']; exact hle
      fin := by rw [hsend]; exact hfin2.1
      now := kNow.trans hnow2, ends := kEnds.trans hends2, agreed := kAgr.trans hagr2
      nagle := kNagle.trans hnagle2, idle := kIdle.trans hidle2
      opened := kOpened.trans hopened2, keep_alive_ms := kKam.trans hkam2
      user_timeout_ms := kUtm.trans hutm2
      generation := hgen'
      tos := kTos.trans htos2, hop_limit := kHop.trans hhop2, settings := kSet.trans hset2
      has_rx_ack_window := kHas.trans hhas2, last_rx_ack_window := kLast.trans hlast2 }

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
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : rxVerd c seg = .accept)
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
      hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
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
    (wv := sg.window.val) hm hft hes hiss_max unaIss hU (unaNxt.trans nxtMax) span maxWin hshift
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
    (k : SynRecvGoKeep c c' sg) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hsynx : x.seg.header.flags.syn = false)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds lwB lwE l nm c' (procInc inc (Entry.received x m :: es))) :
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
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
  not_ended : Fld.not_ended.holds lwB lwE l nm row inc
  not_awaiting_rst : Fld.not_awaiting_rst.holds lwB lwE l nm row inc
  not_pending_abort : Fld.not_pending_abort.holds lwB lwE l nm row inc
  no_owed_rst : Fld.no_owed_rst.holds lwB lwE l nm row inc
  listening_eq : Fld.listening_eq.holds lwB lwE l nm row inc
  phase_eq : Fld.phase_eq.holds lwB lwE l nm row inc
  live_sync : Fld.live_sync.holds lwB lwE l nm row inc
  state_sync : Fld.state_sync.holds lwB lwE l nm row inc
  agreed_scaling_sync : Fld.agreed_scaling_sync.holds lwB lwE l nm row inc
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
  syn_ack_peer_sync : Fld.syn_ack_peer_sync.holds lwB lwE l nm row inc
  ecn_setup_syn_ack : Fld.ecn_setup_syn_ack.holds lwB lwE l nm row inc
  syn_probe_unanswered : Fld.syn_probe_unanswered.holds lwB lwE l nm row inc
  tw_una_max : Fld.tw_una_max.holds lwB lwE l nm row inc
  tw_retransmit_clear : Fld.tw_retransmit_clear.holds lwB lwE l nm row inc
  crossing_offers : Fld.crossing_offers.holds lwB lwE l nm row inc

/-- **The log-observer fields of the processed SYN-RECEIVED row**
(`SynRecvGoLogFields`) against the record's new last log, for any call log
`l ++ r`. The log leaves SYN-RECEIVED for the synchronized phase: the ACK
sets the acknowledged-SYN latch (`hsnd'`, the processed row's `snd_sync`,
`synRecv_go_snd_sync`). `hph`, `hui` and `hfin0` are the old row's
`SynRecvEnv.phase`, `una_iss` and `fin`; `hsettled` is `SynRecvGoInputs`'
settled crossing options. -/
theorem synRecv_go_log_fields {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (k : SynRecvGoKeep c c' sg)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hact : x.d.action = .process) (hacc : x.d.verdict = .accept)
    (hsynx : x.seg.header.flags.syn = false) (hfinx : x.seg.header.flags.fin = false)
    (hackx : x.seg.header.flags.ack = true)
    (hwinx : x.seg.header.window = UInt16.ofNat sg.window.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) :
    SynRecvGoLogFields lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr' : c'.state ≠ .SynReceived := by
    rcases k.state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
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
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      owedReplies inc.agreed inc.proto := by
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
      (inc.proto, .received x) = owedReplies inc.agreed inc.proto
    unfold TcpProtoSpec.owedStep demandedReply
    simp [hact, hph, hacc]
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    go_log (row' := c') (es := Entry.received x m :: es) hm
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' k.nagle (by rw [k.settings]) (by rw [k.settings]) k.user_timeout_ms
      k.keep_alive_ms (by rw [k.settings]) k.tos k.hop_limit k.opened (by rw [k.agreed]) k.fin
  -- The peer's FIN: none before, none after (a segment without <FIN>).
  obtain ⟨rs0, hrs0, -, hrfd, hrkept, hpf, -⟩ := hm.rcv_sync hft hnss
  have hkept0 : keptPeerFin c = none := by
    unfold keptPeerFin
    exact ite_eq_right (by rintro ⟨-, h1, h2⟩; exact hnoKept ⟨h1, h2⟩)
  have hpf0 : peerFinSeq inc.agreed inc.proto = none := by
    rw [hrfin] at hpf
    cases h : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some v => rw [h] at hpf; cases hpf
  have hpf1 : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none :=
    TcpLayerTopDataGeneralGoReact.peerFinSeq_snoc_received_nofin inc.agreed inc.proto x hrs0
      ((hrkept hrfin).trans hkept0) (hrfd.trans hrfin) hfinx
  obtain ⟨hfa1, hla1, htw1, hcl1⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hsynx
      (hpf1.trans hpf0.symm)
  have hof0 : ourFinSeq inc.proto = none := (hm.fin_sent_iff hft).2 hfin0
  have hfa1' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    simp [hfa1, hof0]
  obtain ⟨-, -, la0, -⟩ := hm.state_sync hft
  rw [hst] at la0
  refine
    { in_names := ?_, pair_eq := ?_, receive_mss_ok := fun _ => g_mss, sent_le_now := ?_,
      fin_sent_iff := ?_, no_abort_call := g_abort, fin_called_iff := fun _ => g_closecall,
      settings_sync := g_settings, path_room := ?_, our_syns_ws := ?_, not_ended := ?_,
      not_awaiting_rst := ?_, not_pending_abort := ?_, no_owed_rst := ?_, listening_eq := ?_,
      phase_eq := ?_, live_sync := ?_, state_sync := ?_, agreed_scaling_sync := ?_,
      agreed_sync := ?_, rx_ack_window_sync := ?_, fin_in_closing := ?_,
      listen_sync := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      syn_sent_syns := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      syn_recv_passive := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      syn_recv_reopened := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      syn_recv_not_resumed := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      syn_recv_listen_carried := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      tw_una_max := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      tw_retransmit_clear := hoff _ (by rcases k.state with h | h | h <;> rw [h] <;> rfl),
      unsent_syn_no_syns := hoffA _ rfl, syn_unacked_no_text := hoffA _ rfl,
      syn_ack_peer_sync := hoffA _ rfl, ecn_setup_syn_ack := hoffA _ rfl,
      syn_probe_unanswered := hoffA _ rfl, crossing_offers := ?_ }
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
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed1]
    exact hm.no_owed_rst
  · change listening (entries inc'.log) =
      (match c'.state with | .Listen => true | _ => false)
    have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsynx hm.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hm.listening_eq,
      hst]
    rcases k.state with h | h | h <;> rw [h]
  · change phase inc'.agreed inc'.proto = rowPhase c'
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
    unfold rowPhase
    rcases k.state with h | h | h <;> rw [h]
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
    rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, htw1, hcl1, hla1, hfa1', hpf0, la0]
    rcases k.state with h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · exact absurd h hnfw2
  · intro _ _
    rw [k.agreed, hproto, o_pss, hpeer_syns]
    exact hm.agreed_scaling_sync hft hnss
  · dsimp only [Fld.holds]
    intro _ _
    have hack_seen := TcpLayerTopDataGeneralGoAdvRow.cwnd_list crossingAckSeen
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t
        ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (inc.proto ++ [.received x]) (proj es) hws
    rw [k.agreed, k.ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hm.agreed_sync hft hnss
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun _ hc => ?_⟩
    rw [TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcrossing] at hc
    have ho := hsettled hc
    unfold crossingOptionsSettled at ho ⊢
    rw [hack_seen, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, o_pss, hours, hpeer_syns]
    rcases Bool.or_eq_true_iff.mp ho with h | h
    · exact Bool.or_eq_true_iff.mpr
        (Or.inl (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx inc.proto x h))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h)
  · exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact hackx
      k.has_rx_ack_window k.last_rx_ack_window hwinx
  · intro hs
    rw [k.fin]
    apply k.closed_fin
    intro he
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
    (k : SynRecvGoKeep c c' sg) (hm : RowMatchesInc lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.settings_reads.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hset : ∀ e ∈ es, e.setting = false := by
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  exact TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := nm)
    hm.settings_reads hset k.settings

#print axioms synRecv_go_settings_reads

end Log

/-! ## The receive-side fields -/

section Recv

variable {B E : Type}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc)
open TcpLayerTopDataRunsMem (boardSeqs)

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
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : rxVerd c seg = .accept)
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
    (hact : x.d.action = .process) (hacc : x.d.verdict = .accept)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len))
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
  obtain ⟨-, -, hst', h3, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2cold, h2recv⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  obtain ⟨-, c3, c4, c5, c6, u, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
    hc6, -, -, hc'⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  obtain ⟨-, hcold5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTail.pre_text_shape (c2 := c2) (isAcc := true) rfl
      (by rw [h2recv]; exact recvLimit) hc3 (fun _ => hc4a) (fun h => hc4b (h rfl))
      (fun _ => hc5a) hc5b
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
  have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) := by
    rw [hq, hc']
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, -⟩ :=
    TcpLayerTopDataGeneralGoTextOpen.text_open_accept (bufLaw laws) (runsLaw laws) (c := c5)
      (x := x) (by rw [h5st]; exact h2) (by rw [h5recv]; exact hrfin) (by rw [hxseg]; exact hseg)
      hbytes (by rw [hxseg]; exact hdata) (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hfin)
      hacc hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) hest1
      (by rw [h5buf]; exact recvRing) (by rw [h5early, h5recv]; exact hruns)
      (by rw [h5buf, h5recv]; exact hroom) (by rw [h5recv]; exact hlo)
      (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
      (by rw [h5early, h5recv]; exact hnot) hrcv5 hbuf5 hearly5 noKept5 hc6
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

end Recv

end TcpLayerTopHandshakeSynRecvGoMatch
