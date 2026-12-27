import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Lemmas.Close.Tw.Enter
import TcpLayer.Lemmas.PureAck.PlainRow

/-! # The FIN taken in FIN-WAIT-2

RFC 9293 3.10.7.4, eighth check: in FIN-WAIT-2 a FIN in order advances RCV.NXT over it,
moves the connection to TIME-WAIT, starts the 2 MSL timer and turns off the others; the FIN
is acknowledged.

* `arrive_fin_fin_wait_two`: `arrive_fin` on a FIN-WAIT-2 row that has not taken a FIN gives
  `finTaken`: RCV.NXT one further, the FIN taken, the early runs dropped, the cold mask
  refreshed, TIME-WAIT with the 2 MSL timer, an ACK owed. With every optional feature off
  the refreshed mask has none of the bits `Plain` reads.
* `arrive_text_fin_wait_two`: `arrive_text` on such a row, for a segment with FIN and no text
  at RCV.NXT, below the window's edge: the same row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck

set_option autoImplicit false

namespace TcpLayerFinArrives

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after the FIN: RCV.NXT at `next`, the FIN taken, the early runs dropped, the cold
mask `mask`, TIME-WAIT with the timers `timers`, an ACK owed, the user told. -/
def finTaken (w : conn.Conn B E) (next : U64) (mask : U8) (timers : conn.Timers) : conn.Conn B E :=
  { w with
    changed := true
    early := { w.early with len := 0#usize, dropped := 0#u64 }
    incarnation.recv := { w.incarnation.recv with next := next, fin := true }
    incarnation.cold_mask := mask
    incarnation.ack_owed := true
    incarnation.state := .TimeWait
    incarnation.timers := timers
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := decide (w.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) }

/-- What `arrive_fin` gives on a FIN-WAIT-2 row: `finTaken`, with RCV.NXT one further, the
2 MSL timer alone running, and, on a row with every optional feature off, a cold mask with
none of the bits `Plain` reads and none of `COLD_TX`. -/
structure FinTaken (w : conn.Conn B E) (a : conn.Conn B E) : Prop where
  shape : ∃ next mask timers, a = finTaken w next mask timers
  next : a.incarnation.recv.next.val = w.incarnation.recv.next.val + 1
  timeWait : a.incarnation.timers.time_wait.val =
    min (w.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val
  wake : a.incarnation.timers.wake = a.incarnation.timers.time_wait
  stopped : a.incarnation.timers.retransmit = seq.FAR ∧ a.incarnation.timers.ack = seq.FAR ∧
    a.incarnation.timers.persist = seq.FAR ∧ a.incarnation.timers.idle = seq.FAR
  mask : Plain w → w.agreed.stamps = .Off → 0 < w.send.window.val →
    a.cold_mask.val &&& conn.COLD_TX.val = 0 ∧
    a.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0

theorem arrive_fin_fin_wait_two {w : conn.Conn B E} (state : w.incarnation.state = .FinWait2)
    (fresh : w.incarnation.recv.fin = false)
    (low : w.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ a, arrive.Conn.arrive_fin iR iM eR eM w = ok a ∧ FinTaken w a := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have h1v : (1#u64).val = 1 := rfl
  obtain ⟨next, add, addVal⟩ := Library.ok_of_spec
    (UScalar.add_spec (x := w.incarnation.recv.next) (y := 1#u64) (by rw [hmax, h1v]; omega))
  let x : conn.Conn B E :=
    { w with
      incarnation.recv := { w.incarnation.recv with next := next, fin := true }
      early := { w.early with len := 0#usize, dropped := 0#u64 } }
  obtain ⟨mask, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM x
  obtain ⟨tm, enter, t1, t2, t3, t4, t5, t6⟩ := TcpLayerTimeWait.enter_time_wait_spec iR iM eR eM
    { x with incarnation.cold_mask := mask, incarnation.ack_owed := true, changed := true } w.now
  refine ⟨finTaken w next mask tm, ?_, ⟨⟨next, mask, tm, rfl⟩, by show next.val = _; rw [addVal, h1v], t5, t6,
    ⟨t1, t2, t3, t4⟩, fun plain stamps window => ?_⟩⟩
  · rw [TcpEffect.arrive_fin_eq]
    simp only [fresh, Bool.false_eq_true, ↓reduceIte, add, bind_ok,
      TcpEffect.runs_clear_eq]
    rw [refresh, bind_ok]
    split <;> rename_i h <;>
      first
        | (rw [enter]; rfl)
        | exact absurd (h.symm.trans state) conn.State.noConfusion
  · obtain ⟨-, tx, rx, -⟩ := TcpLayerPureAck.refresh_plain iR iM eR eM refresh
      (plain.frame rfl plain.mask) stamps rfl window
    exact ⟨tx, rx⟩

/-- `arrive_text` on a FIN-WAIT-2 row that has not taken a FIN, for a segment with FIN, no
text, no SYN and no URG, at RCV.NXT below the window's edge: the text step takes nothing and
the segment is whole, so the FIN goes to `arrive_fin`; RCV.NXT stays below `seq.LIMIT`. -/
theorem arrive_text_fin_wait_two {w a : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (state : w.incarnation.state = .FinWait2)
    (room : w.incarnation.recv.next.val < w.incarnation.recv.edge.val)
    (edgeLimit : w.incarnation.recv.edge.val < seq.LIMIT.val)
    (syn : arrive.has sg.flags arrive.SYN = ok false) (urg : arrive.has sg.flags arrive.URG = ok false)
    (fin : arrive.has sg.flags arrive.FIN = ok true) (empty : sg.text = 0#usize)
    (atSeq : seq.lift_seq w.incarnation.recv.next sg.seq = ok w.incarnation.recv.next)
    (run : arrive.Conn.arrive_fin iR iM eR eM w = ok a) (taken : FinTaken w a) :
    arrive.Conn.arrive_text iR iM eR eM w sg bytes = ok a := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have zero : (core.convert.num.FromU64Bool.from false).val = 0 := by
    simp [core.convert.num.FromU64Bool.from]
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨pos, posRun, posVal⟩ := Library.ok_of_spec
    (UScalar.add_spec (x := w.incarnation.recv.next) (y := core.convert.num.FromU64Bool.from false)
      (by rw [hmax, zero]; omega))
  have same : pos = w.incarnation.recv.next := UScalar.eq_of_val_eq (by rw [posVal, zero]; rfl)
  subst same
  have takes : TcpEffect.takesText w.incarnation.state = true := by rw [state]; rfl
  have below : a.incarnation.recv.next < seq.LIMIT := by
    show a.incarnation.recv.next.val < seq.LIMIT.val
    rw [taken.next]; omega
  exact TcpEffect.arrive_text_of_run iR iM eR eM (.run atSeq syn posRun
    (.kept urg (Or.inl rfl)) (.atNext takes empty rfl) (.arrived fin rfl (Or.inr room) run)
    (.below below))

end TcpLayerFinArrives
