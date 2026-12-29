import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.RowsKeptResolution

/-! Ordinary deferral keeps each row's holder and waiter, at any host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {origin before after : Tcp M Bf Rn Rw Ow}

theorem RowsKept.of_deferred (laws : TcpStorageLaws mem) {now : U64} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).LayerInst.deferred before now = ok after) : RowsKept mem origin after :=
  held.trans <| (RowsRel.of_deferred laws run).mono fun _ old _ => by
    rintro (rfl | ⟨_, armed, arm, rfl⟩)
    · exact .refl _
    · obtain ⟨_, again, shape⟩ := TcpEffect.arm_deferred_first_cases _ _ _ _ old _ _
      rw [Library.ok_inj (again.symm.trans arm)] at shape
      have kept : TcpEffect.Keeps (deferRow armed) old := by
        rcases shape with shape | ⟨_, shape⟩ <;> (rw [shape]; keeps_row)
      exact .of_waiter kept

#print axioms RowsKept.of_deferred

end TcpLayerTopJoin
