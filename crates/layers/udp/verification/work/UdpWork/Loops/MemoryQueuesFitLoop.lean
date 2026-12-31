import FictionetLayerUdpCounted.memory_queues_fit_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `memory.queues_fit_loop`

One row a round: the row and the sizes of its two queues: at most `11` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem memory.queues_fit_loop_rounds_le {E : Type _} {P : Type _} {R : Type _}
    (coreconvertAsRefESliceMetaInst : core.convert.AsRef E (Slice Meta))
    (coreconvertAsMutESliceMetaInst : core.convert.AsMut E (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8))
    (fictionet_corelayerRowsRSocketInst : fictionet_core.layer.Rows R (Socket E P)) (rows : R)
    (count : Std.Usize) («at» : Std.Usize) :
    Bounded (memory.queues_fit_loop coreconvertAsRefESliceMetaInst coreconvertAsMutESliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst
        fictionet_corelayerRowsRSocketInst rows count «at») (((count).val - «at».val) * 11 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
  subst hk
  rw [memory.queues_fit_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH := ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
