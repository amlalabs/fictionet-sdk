import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataPlan
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Conn.RtoMs

/-! # Native host planning and offer for a selected loopback data row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The fresh data planner consumes the exact native plan and build results
on the same selected row. At time zero it keeps the row and does not enter
idle restart or the retransmission branch. -/
theorem loopback_echo_six_bytes_plan_row_window
    (window : U16)
    (row : LoopbackTcpRow) (sendSeq : U64) (key : Array U8 32#usize) {micros : Std.U64} (previous : output.Built)
    (state : row.incarnation.state = .Established) (now : row.now = 0#u64)
    (sendMax : row.incarnation.send.max = sendSeq)
    (waits : output.Conn.resume_wait bRef bMut eRef eMut row = ok row)
    (planRun : output.Conn.plan bRef bMut eRef eMut row =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }))
    (buildRun : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut row plan =
        ok (some { plan := plan, header := 20#usize, window := window })) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    plan_row bRef bMut eRef eMut row key micros previous 0#u64 = ok (1#u8, row, built) := by
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := window }
  change plan_row bRef bMut eRef eMut row key micros previous 0#u64 = ok (1#u8, row, built)
  have syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false := by
    unfold user.Conn.syn_unsent
    rw [state]
    cases row.incarnation.isn <;> simp
  have subZero : seq.sub0 0#u64 row.incarnation.last_send = ok 0#u64 := by
    rw [sub0_eq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    change 0 - row.incarnation.last_send.val = 0
    omega
  have noIdle : ¬ (0#u64 : U64) > rtoMs row := by
    intro earlier
    change (rtoMs row).val < (0#u64).val at earlier
    have zero : (0#u64).val = 0 := rfl
    omega
  have fresh : ¬ plan.seq < row.incarnation.send.max := by rw [sendMax]; exact lt_irrefl _
  have sameTime : ¬ (0#u64 : U64) > row.now := by rw [now]; exact lt_irrefl _
  have planNative : output.Conn.plan bRef bMut eRef eMut row = ok (.Segment plan) := planRun
  have buildNative : output.Conn.build bRef bMut eRef eMut row plan = ok (some built) := buildRun
  rw [plan_row_eq, ite_eq_right sameTime, Std.bind_ok, syn, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
    waits, Std.bind_ok, planNative, Std.bind_ok]
  dsimp only
  have positive : plan.text > 0#u64 := by change (6#u64 : U64) > 0#u64; decide
  rw [ite_eq_left positive, subZero, Std.bind_ok, rto_ms_eq, Std.bind_ok,
    ite_eq_right noIdle]
  simp only [fresh, ↓reduceIte]
  rw [buildNative, Std.bind_ok]

/-- The original full receive-window specialization. -/
theorem loopback_echo_six_bytes_plan_row
    (row : LoopbackTcpRow) (sendSeq : U64) (key : Array U8 32#usize) {micros : Std.U64} (previous : output.Built)
    (state : row.incarnation.state = .Established) (now : row.now = 0#u64)
    (sendMax : row.incarnation.send.max = sendSeq)
    (waits : output.Conn.resume_wait bRef bMut eRef eMut row = ok row)
    (planRun : output.Conn.plan bRef bMut eRef eMut row =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }))
    (buildRun : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut row plan =
        ok (some { plan := plan, header := 20#usize, window := 8192#u16 })) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    plan_row bRef bMut eRef eMut row key micros previous 0#u64 = ok (1#u8, row, built) :=
  loopback_echo_six_bytes_plan_row_window 8192#u16 row sendSeq key previous state now sendMax waits planRun buildRun

/-- The actual offer from the selected row picks the prepared six-byte
segment; the native row writeback restores the exact rows of the reached host. -/
theorem loopback_echo_six_bytes_prepare_row_window
    (window : U16)
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) (sendSeq : U64)
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (borrow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some row, put))
    (restore : put (some row) = host.rows)
    (clock : host.clock = 0#u64) (state : row.incarnation.state = .Established)
    (wake : row.incarnation.timers.wake = seq.FAR) (reset : row.reset = .None) (owes : row.owes = true)
    (planned : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let built : output.Built := { plan := plan, header := 20#usize, window := window }
      plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 = ok (1#u8, row, built)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    Tcp.offer vecTcpMemory host slot 0#u64 =
      ok (some 26#usize, { host with prepared := .Row slot, built := built }) := by
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := window }
  have wakeInactive : TcpLayerTier1.offerWakeActive row = false := by
    simp [TcpLayerTier1.offerWakeActive, wake, state]
  have eta : ({ row with owes := true, reset := .None } : LoopbackTcpRow) = row := by
    rw [← reset, ← owes]
  have cast : UScalar.cast .Usize (6#u64 : U64) = 6#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change 6 % 2 ^ UScalarTy.Usize.numBits = 6
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with n | n <;> simp [UScalarTy.numBits, n]
  have length : output.Built.length built = ok 26#usize := by
    unfold output.Built.length
    simp only [built, plan, lift, Std.bind_ok, cast]
    exact StackDifftest.usize_add_eq 20#usize 6#usize 26#usize rfl
  have calls : plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 =
      ok (1#u8, row, built) := planned
  have planOnce : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  change Tcp.offer vecTcpMemory host slot 0#u64 =
    ok (some 26#usize, { host with prepared := .Row slot, built := built })
  rw [Tcp.offer_eq, borrow, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [wakeInactive]
  simp only [Bool.false_eq_true, ↓reduceIte, owes, reset, clock,
    show ¬ (0#u64 : U64) > 0#u64 by decide, Std.bind_ok, Std.uncurry_apply_pair]
  rw [eta, calls, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [planOnce, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, bne_self_eq_false,
    Bool.false_eq_true]
  rw [length, Std.bind_ok, restore]

/-- The original full receive-window specialization. -/
theorem loopback_echo_six_bytes_prepare_row
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) (sendSeq : U64)
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (borrow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some row, put))
    (restore : put (some row) = host.rows)
    (clock : host.clock = 0#u64) (state : row.incarnation.state = .Established)
    (wake : row.incarnation.timers.wake = seq.FAR) (reset : row.reset = .None) (owes : row.owes = true)
    (planned : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
      plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 = ok (1#u8, row, built)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    Tcp.offer vecTcpMemory host slot 0#u64 =
      ok (some 26#usize, { host with prepared := .Row slot, built := built }) :=
  loopback_echo_six_bytes_prepare_row_window 8192#u16 host row slot sendSeq put borrow restore clock state wake reset owes planned

#print axioms loopback_echo_six_bytes_plan_row_window
#print axioms loopback_echo_six_bytes_plan_row
#print axioms loopback_echo_six_bytes_prepare_row_window
#print axioms loopback_echo_six_bytes_prepare_row

end StackGlue.Poll
