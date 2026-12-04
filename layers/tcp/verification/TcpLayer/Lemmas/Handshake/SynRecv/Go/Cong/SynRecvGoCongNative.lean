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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvGoCong

open TcpLayerTopFrame (Fld rowMatchesInc_field)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3 headEs_quiet3)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

section AckStage

open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step take_window_cc zwp_acked_cc)
open TcpLayerTopDataGeneralGoAdvCongCc (CubicShape cc_step_mss advance_una_inner_cc
  advance_una_inner_ece handle_ece_cc prevAfter_zero)

/-- **The ACK of our SYN on a FIN-WAIT-1 row takes no SACK entry** (the row a
CLOSE in SYN-RECEIVED left: SND.UNA = ISS, our SYN and FIN sent, SND.MAX <=
ISS + 2). `arrive_ack_with` runs `ack_of_syn` and then `accept_ack` (RFC 9293
section 3.10.7.4). After the advancing ACK at most the FIN octet is
outstanding, so the scoreboard holds no run past SEG.ACK and RFC 6675's
`IsLost(SND.UNA)` has no evidence (`accept_ack_opened_cong`): the ACK check
leaves the row outside fast recovery, with SMSS kept, no duplicate ACK counted and no
previous loss window. -/
theorem fw1_iss_ack_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack pos : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hring : RingWf lwB c.send_buffer) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmax_lt : c.send.max.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hmax2 : c.send.max.val ≤ c.send.iss.val + 2)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val) (hin2 : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      (ack.val ≤ c.send.iss.val + 1 →
        c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      ((ack.val ≤ c.send.iss.val + 1 ∨
          ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) →
        c2.congestion.cwnd.val ≤ c.congestion.cwnd.val) := by
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨low, lowRun, lowVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have hns : c.incarnation.state ≠ .SynReceived := by
    intro e
    rw [show c.incarnation.state = .FinWait1 from hst] at e
    cases e
  obtain ⟨-, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack low hlift lowRun inside hns
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec sg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨hui, hadv⟩ wnd pos hpos hwnd
  rw [hrun] at hgo
  have h := accept_ack_opened_cong lwB lwE hgo hsacked
    (show c.send.una.val < seq.LIMIT.val by omega) hwfc (Or.inr (Or.inl hst)) hcms1 hring hiss_lo
    (show c.send.iss.val < seq.LIMIT.val by omega) (show c.send.iss.val ≤ c.send.una.val by omega)
    (show c.send.max.val ≤ seq.LIMIT.val by omega) hvalid hbound hflight hadv hin2
    (show c.send.max.val ≤ ack.val + 1 by omega) hnf hprev
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hai => (h.2.2.2.2.1 (Or.inl hai)).2,
    fun hf => (h.2.2.2.2.1 hf).1⟩

#print axioms fw1_iss_ack_cong

end AckStage

/-- **`SynRecvGoCongNative` of the processed SYN-RECEIVED row.** The native
run of the ACK that establishes the connection (`arrive_ack_with` is
`accept_ack` on `synAckedRow`, `accept_ack_opened_cong`) and the receive tail
after it (`open_tail_shape`, which keeps the congestion and cold send state)
leave SMSS, no duplicate ACK counted, no fast recovery and the previous loss
window's end of the old row. The premises are `synRecv_go_send`'s, the old
row's `SynRecvCong.not_fast` and `prev_loss_zero`, SND.UNA = ISS and
`RowReads.synrecv_max`. -/
theorem synRecv_go_cong_native {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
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
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1) :
    SynRecvGoCongNative c c' := by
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
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  -- SND.UNA = ISS and SND.MAX <= ISS + 1: the ACK is at SND.MAX
  have hfull : ack.val = opened.send.max.val := by
    have := congrArg UScalar.val hui
    change ack.val = c.send.max.val
    change c.send.una.val < ack.val at advancing
    change ack.val ≤ c.send.max.val at hin2
    omega
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hack1 : ack.val ≤ c.send.iss.val + 1 := by
    have h := hfull
    change ack.val = c.send.max.val at h
    omega
  obtain ⟨n2mss, n2dup, n2rec, n2prev, n2cwnd, n2recover, n2none, n2ss⟩ :=
    accept_ack_opened_cong (bufLaw laws) (runsLaw laws) (x := opened) hgo' board unaLimit
      congestion (openedState.imp_right Or.inl) mask sendRing issCycle (issUna.trans_lt unaLimit) issUna
      (Nat.le_of_lt maxLimit) rttConfig rtt flight advancing hin2
      (Nat.le_succ_of_le (Nat.le_of_eq hfull.symm)) hnf hprev
  -- `c2`'s state and receive side, for the tail.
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
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  have afterAck := core
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := core
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aa⟩ :=
      afterAck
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
  have k2recv : c2.recv = c.recv := by rw [sameNext]; exact hrecv2
  have cms2 : ColdMaskSound c2 := by rw [sameNext]; exact afterAck.1
  -- The receive tail, with or without <FIN>, keeps the congestion and cold send state
  -- (`open_tail_frame`: it changes only `TailFrame`'s fields).
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 k2recv (fun _ => cms2)
  have keep := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame
  have e_final : c'.congestion = c6.congestion ∧ c'.send_cold = c6.send_cold ∧
      c'.cc.cubic = c6.cc.cubic := by
    rcases hfinal with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [k2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have e_cong : c'.congestion = c2.congestion := by
    rw [e_final.1, keep.cong, hc5s]
  have e_prev : c'.send_cold.prev_loss_end = c2.send_cold.prev_loss_end := by
    rw [e_final.2.1, keep.cold, hc5s]
  have epoch : c'.cc.cubic = c2.cc.cubic := by
    rw [e_final.2.2, show c6.cc.cubic = c5.cc.cubic from by
      unfold TcpLayerTopCloseArriveFinTake.TailFrame at frame
      rw [frame], hc5s]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e_cong]; exact n2mss
  · rw [e_cong]; exact n2dup
  · rw [e_cong]; exact n2rec
  · rw [e_prev, hprev]; exact n2prev
  · rw [e_cong]; exact (n2cwnd (Or.inl hack1)).1
  · rw [epoch]
    exact (n2cwnd (Or.inl hack1)).2
  · rw [e_cong]; exact n2recover
  · rw [e_cong]; exact n2none
  · rw [e_cong]; exact n2ss

#print axioms synRecv_go_cong_native

end TcpLayerTopHandshakeSynRecvGoCong
