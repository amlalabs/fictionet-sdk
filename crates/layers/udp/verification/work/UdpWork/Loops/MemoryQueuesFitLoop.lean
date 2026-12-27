import FictionetLayerUdpCounted.memory_Layout
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `memory.queues_fit_loop`

One row a round: the row and its four arenas: at most `6` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem memory.queues_fit_loop_rounds_le {E : Type _} {P : Type _} {R : Type _}
    (coreconvertAsRefESliceMetaInst : core.convert.AsRef E (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (fictionet_corelayerRowsRSocketInst : fictionet_core.layer.Rows R (Socket E P)) (rows : R)
    (layout : memory.Layout) (half : Std.Usize) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (memory.queues_fit_loop coreconvertAsRefESliceMetaInst coreconvertAsRefPSliceU8Inst
        fictionet_corelayerRowsRSocketInst rows layout half count «at») (((count).val - «at».val) *
        6 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing rows layout half «at» with
  | _ k ih =>
  subst hk
  rw [memory.queues_fit_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ rows layout half, Bounded (memory.queues_fit_loop coreconvertAsRefESliceMetaInst
        coreconvertAsRefPSliceU8Inst fictionet_corelayerRowsRSocketInst rows layout half count
        nxt) (((count).val - nxt.val) * 6 + 0) :=
      fun rows layout half => ih _ (by scalar_tac) rows layout half nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
