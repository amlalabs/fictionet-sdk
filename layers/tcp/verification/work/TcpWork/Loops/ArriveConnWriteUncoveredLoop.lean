import FictionetLayerTcpCounted.arrive_Conn_write_uncovered_loop
import TcpWork.Flight.RingWriteAt
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `arrive.Conn.write_uncovered_loop`

One held run a round below `len`: the step, the storage callback, and at
most one `ring.Ring.write_at` of a piece of `data` (`7` steps and one a
byte, at most `data`'s length). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.write_uncovered_loop_rounds_le {B : Type _} {E : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (r : ring.Ring B)
    (t : E) (start_pos : Std.U64) (data : Slice Std.U8) (base : Std.U64) (end_pos : Std.U64)
    (cur : Std.U64) (i : Std.Usize) (len : Std.Usize) :
    Bounded (arrive.Conn.write_uncovered_loop coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst r t start_pos data base end_pos
      cur i len) ((len.val - i.val) * (9 + data.length)) := by
  generalize hX : 9 + data.length = X
  generalize hk : len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing r cur i with
  | _ k ih =>
  subst hk
  rw [arrive.Conn.write_uncovered_loop]
  bound_ite
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, -⟩ := h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i len (by scalar_tac)
    have hstep : (len.val - i.val) * X = (len.val - nxt.val) * X + X :=
      Counted.mul_step X hnxtv (by scalar_tac)
    have IH : ∀ r cur, Bounded (arrive.Conn.write_uncovered_loop coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst r t start_pos data base end_pos
        cur nxt len) ((len.val - nxt.val) * X) :=
      fun r cur => ih _ (by scalar_tac) r cur nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
