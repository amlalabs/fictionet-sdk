import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientQueue
import StackProofs.Top.Glue.PollPublicTcpLoopbackWindow
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Conn.UpdateStep

/-! # Native warm data plan for the loopback echo -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- After queueing exactly six bytes, the warm native planner of an established row
whose window and congestion window have room selects all six at the current send
sequence with PSH and ACK. -/
theorem loopback_echo_six_bytes_plan_warm {row : LoopbackTcpRow} {sendSeq : U64}
    (state : row.incarnation.state = .Established)
    (sendNext : row.incarnation.send.next = sendSeq) (sendUna : row.incarnation.send.una = sendSeq)
    (window : 6 ≤ row.incarnation.send.window.val) (cwndReady : 6 ≤ row.incarnation.congestion.cwnd.val)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64) (sendFin : row.incarnation.send.fin = .None)
    (sendIssNe : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (resend : row.incarnation.resend = .No) (noPathRetry : row.flight.retry_end = 0#u64)
    (coldMask : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8)
    (tx : ring.Ring (alloc.vec.Vec U8)) (txLen : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    output.Conn.plan bRef bMut eRef eMut queued =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  have seqEq : queued.incarnation.send.next = queued.incarnation.send.una :=
    sendNext.trans sendUna.symm
  have six : UScalar.cast .U64 (6#usize : Usize) = 6#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have unsent : conn.Conn.unsent bRef bMut eRef eMut queued = ok 6#u64 := by
    unfold conn.Conn.unsent
    have queuedLen : queued.send_buffer.len = 6#usize := txLen
    have zero : core.num.U64.saturating_sub queued.incarnation.send.una queued.incarnation.send.una =
        0#u64 := UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    have sixSubZero : core.num.U64.saturating_sub 6#u64 0#u64 = 6#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; rfl)
    rw [queuedLen, seqEq, TcpEffect.sub0_eq, Std.bind_ok, six, lift, Std.bind_ok,
      TcpEffect.sub0_eq, zero, sixSubZero]
  have fast : TcpEffect.sendableFastGuard queued 6#u64 = true := by
    have win : (6#u64 : U64) ≤ queued.incarnation.send.window := window
    simp [TcpEffect.sendableFastGuard, seqEq, win]
  have cwnd : ¬ queued.incarnation.congestion.cwnd < 6#u64 := by
    intro lt
    change queued.incarnation.congestion.cwnd.val < (6#u64).val at lt
    have bound := cwndReady
    have valSix : (6#u64).val = 6 := rfl
    change row.incarnation.congestion.cwnd.val < (6#u64).val at lt
    omega
  have minCwnd : seq.min64 queued.incarnation.congestion.cwnd 6#u64 = ok 6#u64 := by
    rw [TcpEffect.min64_eq]
    simp [TcpEffect.lesser, cwnd]
  have minMss : seq.min64 6#u64 queued.incarnation.agreed.send_mss = ok 6#u64 := by
    have hMss : queued.incarnation.agreed.send_mss = 1460#u64 := sendMss
    rw [hMss]
    rfl
  have sendable : output.Conn.sendable_unsent bRef bMut eRef eMut queued 6#u64
      queued.incarnation.agreed.send_mss = ok 6#u64 :=
    (TcpEffect.sendable_unsent_effect bRef bMut eRef eMut _ _ _ _).2 (.fast fast minCwnd minMss)
  have noFin : output.Conn.fin_goes bRef bMut eRef eMut queued 6#u64 6#u64 = ok false := by
    unfold output.Conn.fin_goes
    change (match row.incarnation.send.fin with
      | .None => ok false
      | .Queued => ok (true && decide ((6#u64 : U64) = 6#u64))
      | .Sent at_ => ok (decide (row.incarnation.send.next ≤ at_) &&
          decide ((6#u64 : U64) = 6#u64))) = _
    rw [sendFin]
  have planEq : ({
      seq := queued.incarnation.send.next, text := 6#u64,
      flags := TcpEffect.planNewTextFlags 6#u64 false } : output.Plan) = plan := by
    have next : queued.incarnation.send.next = sendSeq := sendNext
    rw [next]
    rfl
  have text : output.Conn.plan_new_text bRef bMut eRef eMut queued 6#u64 6#u64 =
      ok (.Segment plan) := by
    rw [← planEq]
    exact (TcpEffect.plan_new_text_effect bRef bMut eRef eMut _ _ _ _).2 (.segment noFin (by decide))
  have warm : queued.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8 := coldMask
  have fresh : output.Conn.plan_new bRef bMut eRef eMut queued = ok (.Segment plan) :=
    (TcpEffect.plan_new_effect bRef bMut eRef eMut _ _).2 (.warm_pos unsent (by decide) warm sendable text)
  have retry : flight.Flight.has_retry queued.flight = ok false := by
    unfold flight.Flight.has_retry
    have idle : queued.flight.retry_end = 0#u64 := noPathRetry
    rw [idle]
    rfl
  have openPlan : output.Conn.plan_open bRef bMut eRef eMut queued = ok (.Segment plan) :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut _ _).2
      (.fresh sendIssNe resend (Or.inl retry) fresh)
  exact (TcpEffect.plan_effect bRef bMut eRef eMut _ _).2 (.opened (Or.inl state) openPlan)

/-- The same plan on the pair fixture's established row. -/
theorem loopback_echo_six_bytes_plan
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (txLen : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    output.Conn.plan bRef bMut eRef eMut queued =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }) :=
  loopback_echo_six_bytes_plan_warm est.state est.sendNext est.sendUna (by rw [est.sendWindow]; decide)
    (Nat.le_trans (by decide) est.cwndReady) est.sendMss est.sendFin est.sendIssNe est.resend est.noPathRetry
    (by rw [est.coldMask, TcpEffect.planNewColdMask_eq]; decide) tx txLen

/-- Fast data header build with the actual native advertised window. -/
theorem loopback_echo_six_bytes_build_window
    {row : LoopbackTcpRow} (window : U16) (sendSeq : U64)
    (noStamps : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (tx : ring.Ring (alloc.vec.Vec U8))
    (windowField : output.Conn.window_field bRef bMut eRef eMut
      { row with owes := true, send_buffer := tx } (arrive.ACK ||| arrive.PSH) = ok window) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    output.Conn.build bRef bMut eRef eMut queued plan = ok (some built) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := window }
  have fastHeader : output.Conn.needs_full_header bRef bMut eRef eMut queued plan = ok false := by
    have masked : queued.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := txWarm
    rw [TcpEffect.needs_full_header_val, masked]
    dsimp only [plan]
    unfold arrive.ACK arrive.PSH arrive.SYN
    rfl
  have stamps : queued.incarnation.agreed.stamps = .Off := noStamps
  have fastBuilt : output.Built.mk plan
      (TcpEffect.buildFastHeader queued.incarnation.agreed.stamps) window = built := by
    rw [stamps]
    rfl
  change output.Conn.build bRef bMut eRef eMut queued plan = ok (some built)
  rw [← fastBuilt]
  refine (TcpEffect.build_effect bRef bMut eRef eMut _ _ _).2
    (.fast windowField fastHeader ?_)
  have cast : UScalar.cast .Usize (6#u64 : U64) = 6#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change 6 % 2 ^ UScalarTy.Usize.numBits = 6
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with width | width <;> simp [UScalarTy.numBits, width]
  rw [stamps]
  dsimp only [plan]
  rw [cast]
  unfold TcpEffect.buildFastCap
  decide

/-- Build the exact header and full advertised window for the planned data.
The reached receive ring is still empty and has space for 8192 bytes. -/
theorem loopback_echo_six_bytes_build_fast
    {row : LoopbackTcpRow} {sendSeq recvNext : U64}
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvLen : row.recv_buffer.len = 0#usize)
    (recvEdge : row.incarnation.recv.edge.val = recvNext.val + 8192)
    (recvNextEq : row.incarnation.recv.next = recvNext)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (noStamps : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (tx : ring.Ring (alloc.vec.Vec U8)) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    output.Conn.build bRef bMut eRef eMut queued plan = ok (some built) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
  have offered : conn.Conn.window_offered bRef bMut eRef eMut queued = ok 8192#u64 := by
    have buf : queued.recv_buffer = row.recv_buffer := rfl
    have read : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
    have cap : row.recv_buffer.storage.slice.len = 8192#usize :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact recvCap)
    have room : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.room
      rw [read, Std.bind_ok, cap, recvLen]
      obtain ⟨v, run, val⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
      rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using val)] at run
    have kept : core.num.U64.saturating_sub queued.incarnation.recv.edge queued.incarnation.recv.next =
        8192#u64 := UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val]
      change row.incarnation.recv.edge.val - row.incarnation.recv.next.val = (8192#u64).val
      rw [recvEdge, recvNextEq]
      have val : (8192#u64).val = 8192 := rfl
      omega)
    have cast : UScalar.cast .U64 8192#usize = 8192#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
      TcpEffect.sub0_eq, Std.bind_ok, buf, room, kept, cast, ↓reduceIte]
  have shift : (8192#u64 >>> 0#u8 : Result U64) = ok 8192#u64 := by
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec (U64.ShiftRight_spec 8192#u64 0#u8 (by decide))
    rwa [show v = 8192#u64 from UScalar.eq_of_val_eq (by simpa using val)] at run
  have windowField : output.Conn.window_field bRef bMut eRef eMut queued plan.flags = ok 8192#u16 := by
    have cast : UScalar.cast .U16 8192#u64 = 8192#u16 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    have scale : queued.incarnation.agreed.receive_shift = 0#u8 := receiveShift
    rw [← cast]
    refine (TcpEffect.window_field_effect bRef bMut eRef eMut _ _ _).2
      (.scaled (by dsimp only [plan]; unfold arrive.ACK arrive.PSH arrive.SYN; decide)
        offered (by rw [scale]; exact shift) (by rw [TcpEffect.min64_eq]; rfl))
  exact loopback_echo_six_bytes_build_window 8192#u16 sendSeq noStamps txWarm tx windowField

/-- Build the exact header and full advertised window for the planned data.
The reached receive ring is still empty and has space for 8192 bytes. -/
theorem loopback_echo_six_bytes_build
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    output.Conn.build bRef bMut eRef eMut queued plan = ok (some built) :=
  loopback_echo_six_bytes_build_fast est.recvBufCap est.recvBufLen est.recvEdge est.recvNextEq
    est.receiveShift est.stampsOff (by rw [est.coldMask, conn.COLD_TX_eq]; decide) tx

/-- Six received bytes leave the previous right edge 8186 bytes ahead. The
native window is 8186 before and after the application consumes those bytes. -/
theorem loopback_echo_receive_window_8186 (row : LoopbackTcpRow)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvLen : row.recv_buffer.len = 0#usize ∨ row.recv_buffer.len = 6#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64) :
    conn.Conn.window_offered bRef bMut eRef eMut row = ok 8186#u64 := by
  rcases recvLen with empty | six
  · exact loopback_receive_window_kept row 8186#u16 0#usize recvCap empty recvEdge sendMss
      (by decide) (by decide)
  · exact loopback_receive_window_kept row 8186#u16 6#usize recvCap six recvEdge sendMss
      (by decide) (by decide)

/-- The retained six-byte receive-window advertisement fits the unscaled TCP field. -/
theorem loopback_echo_receive_window_field_8186 (row : LoopbackTcpRow) (flags : U8)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvLen : row.recv_buffer.len = 0#usize ∨ row.recv_buffer.len = 6#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (shift : row.incarnation.agreed.receive_shift = 0#u8)
    (notSyn : flags &&& arrive.SYN = 0#u8) :
    output.Conn.window_field bRef bMut eRef eMut row flags = ok 8186#u16 := by
  rcases recvLen with empty | six
  · exact loopback_receive_window_field row flags 8186#u16 0#usize recvCap empty recvEdge
      sendMss shift notSyn (by decide) (by decide)
  · exact loopback_receive_window_field row flags 8186#u16 6#usize recvCap six recvEdge
      sendMss shift notSyn (by decide) (by decide)

#print axioms loopback_echo_six_bytes_build_window
#print axioms loopback_echo_six_bytes_plan
#print axioms loopback_echo_six_bytes_build_fast
#print axioms loopback_echo_six_bytes_build

end StackGlue.Poll
