import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReceiveWire
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseReceiveRow
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceive
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Lemmas.Data.General.Predicted.Window

/-! # Native synchronized receive of the reverse bare FIN|ACK -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Exact field readback for a drained open client about to receive the server's final FIN. The native echo window is retained at 8186. -/
structure LoopbackReverseFinReceiveReady (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait2
  recvFin : row.incarnation.recv.fin = false
  recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186
  recvSpace : 2 ^ 32 ≤ row.incarnation.recv.next.val
  recvBound : row.incarnation.recv.next.val + 1 < seq.LIMIT.val
  sendSpace : 2 ^ 32 ≤ row.incarnation.send.una.val
  sendBound : row.incarnation.send.una.val < 2 ^ 62
  sendDrained : row.incarnation.send.max = row.incarnation.send.una
  sendWindow : row.incarnation.send.window = 8185#u64
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  sendEmpty : row.send_buffer.len = 0#usize
  stamps : row.incarnation.agreed.stamps = .Off
  ecn : row.incarnation.agreed.ecn = .Off
  idle : row.incarnation.idle = .Off
  lastKeepAlive : row.incarnation.last_keep_alive = seq.FAR

/-- State changes retained by the actual synchronized FIN receive. -/
structure LoopbackReverseFinReceived (before after : LoopbackTcpRow) : Prop where
  state : after.incarnation.state = .TimeWait
  next : after.incarnation.recv.next.val = before.incarnation.recv.next.val + 1
  fin : after.incarnation.recv.fin = true
  ack : after.incarnation.ack_owed = true
  owes : after.owes = true
  edge : after.incarnation.recv.edge = before.incarnation.recv.edge
  sendUna : after.incarnation.send.una = before.incarnation.send.una
  sendMax : after.incarnation.send.max = before.incarnation.send.max
  sendNext : after.incarnation.send.next = before.incarnation.send.next
  window : after.incarnation.send.window = 8185#u64
  sendRing : after.send_buffer = before.send_buffer
  recvRing : after.recv_buffer = before.recv_buffer
  agreed : after.incarnation.agreed = before.incarnation.agreed
  generation : after.generation = before.generation
  ownership : after.orphaned = before.orphaned
  reports : after.reports = before.reports
  reset : after.reset = before.reset

structure LoopbackReverseFinTimers (before after : LoopbackTcpRow) : Prop where
  retransmit : after.incarnation.timers.retransmit = seq.FAR
  ack : after.incarnation.timers.ack = seq.FAR
  persist : after.incarnation.timers.persist = seq.FAR
  idle : after.incarnation.timers.idle = seq.FAR
  deadline : after.incarnation.timers.time_wait.val = min (before.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val
  wake : after.incarnation.timers.wake = after.incarnation.timers.time_wait

private theorem lift_exact (base : U64) (wire : U32)
    (lo : 2 ^ 32 ≤ base.val) (hi : base.val < 2 ^ 62) (encode : seq.wire base = ok wire) :
    seq.lift_seq base wire = ok base := by
  obtain ⟨v, run, val⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire hi)
  have same : v = base :=
    UScalar.eq_of_val_eq (val.trans (TcpLayerTopDataGeneralPredicted.lifted_self base wire lo encode))
  rwa [same] at run

private theorem receive_empty_unsent (row : LoopbackTcpRow) (empty : row.send_buffer.len = 0#usize) :
    conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
  have zero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  rw [conn.Conn.unsent_eq, empty, zero]
  simp only [TcpEffect.sub0_eq, Std.bind_ok, lift]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [Library.u64_saturating_sub_val]

/-- Execute the general synchronized receive branch. The FIN with an ACK of
current UNA does not consume already drained send data. -/
theorem loopback_native_receive_reverse_fin_open_with_frame (row : LoopbackTcpRow) (ready : LoopbackReverseFinReceiveReady row)
    (bytes : Slice U8) (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (wireSeq : seq.wire row.incarnation.recv.next = ok seg.seq)
    (wireAck : seq.wire row.incarnation.send.una = ok seg.ack)
    (flags : seg.flags = arrive.ACK ||| arrive.FIN)
    (empty : seg.text = 0#usize) (advertised : seg.window = 8185#u16) :
    ∃ after, arrive.Conn.arrive_open_general_with bRef bMut eRef eMut row seg bytes sack 0#u8 false =
      ok (.None, after) ∧ LoopbackReverseFinReceived row after ∧ LoopbackReverseFinTimers row after ∧
      LoopbackReverseFinRowFrame row after ∧
      after.incarnation.send.fin = row.incarnation.send.fin ∧
      after.incarnation.send.iss = row.incarnation.send.iss := by
  let pos := row.incarnation.recv.next
  let ack := row.incarnation.send.una
  have posBound : pos.val < 2 ^ 62 := by
    have limit := seq.LIMIT_val
    change row.incarnation.recv.next.val < 2 ^ 62
    have h := ready.recvBound
    omega
  have posLift := lift_exact pos seg.seq ready.recvSpace posBound wireSeq
  have ackLift := lift_exact ack seg.ack ready.sendSpace ready.sendBound wireAck
  have shifted : core.convert.num.FromU64U16.from seg.window <<< row.incarnation.agreed.send_shift =
      ok 8185#u64 := by
    rw [advertised, ready.sendShift]
    change ((8185#u64 : U64) <<< (0#u8 : U8)) = _
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec (U64.ShiftLeft_spec 8185#u64 0#u8 (by decide))
    have exactValue : v.val = 8185 := by
      change v.val = 8185 % U64.size at val
      rw [val]
      rw [show U64.size = 2 ^ 64 by rw [U64.size, U64.numBits]; rfl]
      decide
    rwa [show v = 8185#u64 from UScalar.eq_of_val_eq exactValue] at run
  let started := acceptAckStart row 8185#u64
  let windowed := acceptAckRxWindow started seg.window
  obtain ⟨wl, line⟩ : ∃ wl, loopbackEchoWindowLine windowed.incarnation.send.wl1
      windowed.incarnation.send.wl2 pos ack = ok wl := by
    unfold loopbackEchoWindowLine
    simp only [TcpEffect.wire_eq, seq.le32, lift, Std.bind_ok]
    split <;> simp only [Std.bind_ok] <;> exact ⟨_, rfl⟩
  let updated : LoopbackTcpRow := { windowed with incarnation.send.wl1 := wl.1, incarnation.send.wl2 := wl.2 }
  have windowRun : arrive.Conn.update_window_scaled bRef bMut eRef eMut windowed pos ack 8185#u64 =
      ok updated :=
    loopback_echo_update_window_at windowed pos ack 8185#u64 wl ready.sendWindow line
  have takeWindow : arrive.Conn.take_window bRef bMut eRef eMut windowed pos ack ack 8185#u64 =
      ok updated := by
    have base : arrive.Conn.update_window bRef bMut eRef eMut windowed pos ack seg.window = ok updated := by
      unfold arrive.Conn.update_window
      simp only [lift, Std.bind_ok, TcpLayerTopCloseArriveAckOfSynSpec.cast_window_eq]
      have sh : core.convert.num.FromU64U16.from seg.window <<< windowed.incarnation.agreed.send_shift =
          ok 8185#u64 := shifted
      rw [sh, Std.bind_ok]
      exact windowRun
    exact TcpLayerTopDataGeneralPredictedWindow.take_window_same_ack bRef bMut eRef eMut windowed updated
      pos ack 8185#u64 seg.window shifted (by rw [show windowed.incarnation.send.window = _ from ready.sendWindow]; decide)
      base
  have ackStage : arrive.Conn.arrive_ack_with bRef bMut eRef eMut row seg sack 0#u8 = ok (.Go, updated) := by
    have notSyn : row.incarnation.state ≠ .SynReceived := by rw [ready.state]; intro h; cases h
    have inside : AckInside row ack := .of_una_le (Nat.le_refl _) (by rw [ready.sendDrained])
    have noSynStep : ¬ AckOfSynDue row ack := fun h => Nat.lt_irrefl _ h.2
    have ackHere : arrive.Conn.accept_ack bRef bMut eRef eMut row seg sack 0#u8 ack = ok (.Go, updated) := by
      have notTw : row.incarnation.state ≠ .TimeWait := by rw [ready.state]; intro h; cases h
      have windowOpen : (8185#u64 : U64) ≠ 0#u64 := by decide
      have liveWin : started.incarnation.send.window ≠ 0#u64 := ready.sendWindow ▸ windowOpen
      have liveWin' : updated.incarnation.send.window ≠ 0#u64 := ready.sendWindow ▸ windowOpen
      have afterAck : arrive.Conn.after_ack bRef bMut eRef eMut updated = ok (.Go, updated) := by
        apply after_ack_other_state_eq
        all_goals change row.incarnation.state ≠ _; rw [ready.state]; intro h; cases h
      refine (accept_ack_effect bRef bMut eRef eMut row seg sack 0#u8 ack _).2
        (.active shifted notTw (.skip (Or.inl rfl)) (.plain (Or.inl ready.ecn))
          (.keep (Or.inl (le_refl _)) (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
          (.keep (Or.inl rfl)) (.take (le_refl _) ?_ posLift takeWindow)
          (.keep ⟨liveWin, liveWin'⟩) (.off ?_) afterAck)
      · change row.incarnation.send.max ≤ row.incarnation.send.una
        rw [ready.sendDrained]
      · change row.incarnation.send.una ≤ row.incarnation.send.max
        rw [ready.sendDrained]
      · unfold alive.Conn.idle_on
        change (match row.incarnation.idle with | .Off => ok false | .On => ok true) = _
        rw [ready.idle]
    exact (arrive_ack_with_effect bRef bMut eRef eMut row seg sack 0#u8 _).2
      (.accept ackLift inside (fun h => notSyn h.1) (.kept noSynStep) ackHere)
  have noRst : arrive.has seg.flags arrive.RST = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq, arrive.RST_eq]
    rfl
  have noSyn : arrive.has seg.flags arrive.SYN = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    rfl
  have ackFlag : arrive.has seg.flags arrive.ACK = ok true := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have noUrg : arrive.has seg.flags arrive.URG = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq, arrive.URG_eq]
    rfl
  have noCwr : arrive.has seg.flags arrive.CWR = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq, arrive.CWR_eq]
    rfl
  have segLen : arrive.segment_length seg = ok 1#u64 := by
    have small : seg.text.val < 4294967296 := by rw [empty]; decide
    obtain ⟨len, run, val⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.segment_length_spec seg small)
    have value : len.val = 1 := by
      rw [val, flags, empty, arrive.ACK_eq, arrive.FIN_eq]
      rfl
    rwa [show len = 1#u64 from UScalar.eq_of_val_eq value] at run
  have receiveWindow : conn.Conn.receive_window bRef bMut eRef eMut row = ok 8186#u64 := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val, ready.recvEdge]
    change row.incarnation.recv.next.val + 8186 - row.incarnation.recv.next.val = 8186
    omega
  have accepted : arrive.acceptable pos 8186#u64 seg.seq 1#u64 = ok true := by
    rw [TcpEffect.acceptable_eq, posLift]
    simp only [Std.bind_ok]
    have sub : core.num.U64.saturating_sub pos pos = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    rw [sub, ite_eq_right (by decide : (1#u64 : U64) ≠ 0#u64)]
    rfl
  have noPaws : arrive.Conn.paws_rejects bRef bMut eRef eMut row seg = ok false := by
    obtain ⟨b, run, facts⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_spec bRef bMut eRef eMut row seg
    cases b with
    | false => exact run
    | true =>
      have stamps := ((facts.mp rfl).2.1)
      rw [ready.stamps] at stamps
      cases stamps
  let reads : OpenReads := ⟨false, 1#u64, false, 8186#u64, true, pos, false, true, false⟩
  have sentSynAck : user.Conn.syn_ack_unsent bRef bMut eRef eMut row = ok false := by
    rw [TcpEffect.syn_ack_unsent_eq]
    simp [TcpEffect.synAckUnsent, ready.state]
  have checks : OpenChecks bRef bMut eRef eMut row seg reads :=
    ⟨noRst, sentSynAck, segLen, noPaws, receiveWindow, accepted, posLift, noSyn, ackFlag, noUrg⟩
  have room : updated.incarnation.recv.next < updated.incarnation.recv.edge := by
    change row.incarnation.recv.next.val < row.incarnation.recv.edge.val
    rw [ready.recvEdge]
    omega
  obtain ⟨after, textRun, state, next, fin, ackOwed, edge, recvRing, sendRing, send, agreed,
    generation, ownership, reports, reset, retrans, ackTimer, persist, idleTimer, deadline, wake, frame⟩ :=
    loopback_native_receive_reverse_fin_at_next_with_frame updated seg bytes ready.state ready.recvFin room ready.recvSpace
      ready.recvBound wireSeq flags empty
  have heard : alive.Conn.heard bRef bMut eRef eMut updated updated.now = ok updated :=
    TcpLayerHeard.heard_off_far bRef bMut eRef eMut updated updated.now ready.idle ready.lastKeepAlive
  have mark : GoMark bRef bMut eRef eMut updated false true false updated := by
    have run : GoMark bRef bMut eRef eMut updated false true false
        { updated with incarnation.ecn := ecnCleared updated false } := .unmarked (Or.inl rfl)
    rwa [ecnCleared_no_cwr] at run
  have unsent := receive_empty_unsent after ((congrArg (fun r => r.len) sendRing).trans ready.sendEmpty)
  let returned := { after with owes := true }
  have owes : GoOwes bRef bMut eRef eMut (answerOutside true after) returned := by
    have notClosed : after.incarnation.state ≠ .Closed := by rw [state]; intro h; cases h
    have run := GoOwes.live (iR := bRef) (iM := bMut) (eR := eRef) (eM := eMut) notClosed unsent
    have more : moreOwed after 0#u64 = true := by simp [moreOwed, ackOwed]
    rwa [more] at run
  have tail : GoTail bRef bMut eRef eMut updated seg bytes false true returned :=
    .run heard (.kept (Or.inr ready.stamps)) noCwr mark textRun owes
  have step := (arrive_open_general_with_effect bRef bMut eRef eMut row seg bytes sack 0#u8 false .None returned).2
    (.go checks rfl rfl rfl rfl ackStage tail)
  have kept : LoopbackReverseFinTimers row returned :=
    ⟨retrans, ackTimer, persist, idleTimer, deadline, wake⟩
  have frameFromInput : LoopbackReverseFinRowFrame row returned :=
    ⟨frame.ends, frame.txSum, frame.txMax, frame.retry, frame.idle, frame.resend, frame.keepAlive, frame.now,
      frame.cold⟩
  exact ⟨returned, step, ⟨state, next, fin, ackOwed, rfl, edge,
    show after.incarnation.send.una = _ from (congrArg conn.Sending.una send).trans rfl,
    show after.incarnation.send.max = _ from (congrArg conn.Sending.max send).trans rfl,
    show after.incarnation.send.next = _ from (congrArg conn.Sending.next send).trans rfl,
    (congrArg conn.Sending.window send).trans ready.sendWindow,
    sendRing, recvRing, agreed, generation, ownership, reports, reset⟩, kept, frameFromInput,
    (congrArg conn.Sending.fin send).trans rfl, (congrArg conn.Sending.iss send).trans rfl⟩

theorem loopback_native_receive_reverse_fin_open (row : LoopbackTcpRow) (ready : LoopbackReverseFinReceiveReady row)
    (bytes : Slice U8) (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (wireSeq : seq.wire row.incarnation.recv.next = ok seg.seq)
    (wireAck : seq.wire row.incarnation.send.una = ok seg.ack)
    (flags : seg.flags = arrive.ACK ||| arrive.FIN)
    (empty : seg.text = 0#usize) (advertised : seg.window = 8185#u16) :
    ∃ after, arrive.Conn.arrive_open_general_with bRef bMut eRef eMut row seg bytes sack 0#u8 false =
      ok (.None, after) ∧ LoopbackReverseFinReceived row after ∧ LoopbackReverseFinTimers row after := by
  obtain ⟨after, run, result, timers, _⟩ :=
    loopback_native_receive_reverse_fin_open_with_frame row ready bytes seg sack wireSeq wireAck flags empty advertised
  exact ⟨after, run, result, timers⟩

#print axioms loopback_native_receive_reverse_fin_open_with_frame
#print axioms loopback_native_receive_reverse_fin_open

end StackGlue.Poll
