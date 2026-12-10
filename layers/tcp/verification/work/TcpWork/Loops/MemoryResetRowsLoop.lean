import FictionetLayerTcpCounted.memory_reset_rows_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `memory.reset_rows_loop`

One index a round below `count`: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem memory.reset_rows_loop_rounds_le {B : Type _} {E : Type _} {R : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (fictionet_corelayerRowsRConnInst : fictionet_core.layer.Rows R (conn.Conn B E)) (rows : R)
    (count : Std.Usize) («at» : Std.Usize) :
    Bounded (memory.reset_rows_loop coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
        coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
        fictionet_corelayerRowsRConnInst rows count «at») (((count).val - «at».val) * 2) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing rows «at» with
  | _ k ih =>
  subst hk
  rw [memory.reset_rows_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ rows, Bounded (memory.reset_rows_loop coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
        fictionet_corelayerRowsRConnInst rows count nxt) (((count).val - nxt.val) * 2) :=
      fun rows => ih _ (by scalar_tac) rows nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
