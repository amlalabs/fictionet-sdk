import FictionetLayerTcpCounted.memory_Layout
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpWork.Hosts.RowFits

/-! # Rounds of `memory.buffers_fit_loop`

One row a round below `count`: one step, the row read and `memory.row_fits`
(`memory.row_fits.work`). `output.shift_for`'s work enters as a bound `S` for
every capacity. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B : Type _} {E : Type _} {R : Type _}

theorem memory.buffers_fit_loop_rounds_le
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (fictionet_corelayerRowsRConnInst : fictionet_core.layer.Rows R (conn.Conn B E)) (rows : R)
    (layout : memory.Layout) (count «at» : Std.Usize) (S : Nat)
    (shiftWork : ∀ capacity, Bounded (output.shift_for capacity) S) :
    Bounded (memory.buffers_fit_loop coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst fictionet_corelayerRowsRConnInst
      rows layout count «at»)
      ((count.val - «at».val) * (3 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * S +
        2 * assemble.Runs.capacity.cost)) := by
  have fits : ∀ row, Bounded (memory.row_fits coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      row layout) (1 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * S +
        2 * assemble.Runs.capacity.cost) :=
    fun row => memory.row_fits.work coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row layout S shiftWork
  rw [show 3 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * S +
      2 * assemble.Runs.capacity.cost = 2 + (1 + 2 * ring.Ring.capacity.cost +
        memory.MAX_HALF.cost + 2 * S + 2 * assemble.Runs.capacity.cost) by omega]
  generalize 1 + 2 * ring.Ring.capacity.cost + memory.MAX_HALF.cost + 2 * S +
    2 * assemble.Runs.capacity.cost = F at fits ⊢
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
  subst hk
  rw [memory.buffers_fit_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep : (count.val - «at».val) * (2 + F) = (count.val - nxt.val) * (2 + F) + (2 + F) :=
      Counted.mul_step (2 + F) hnxtv (by scalar_tac)
    have IH : Bounded (memory.buffers_fit_loop coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
        fictionet_corelayerRowsRConnInst rows layout count nxt) ((count.val - nxt.val) * (2 + F)) :=
      ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_walk_split
    bound_prep
    all_goals omega
  · bound_done

end fictionet_layer_tcp.Counted
