import TcpLayer.Lemmas.Timers.DeferRowWindow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.TextSince

/-! # Text that the layer below puts off keeps the time it waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- `deferred`, by which the layer below puts the segment off. -/
theorem TextSince.of_deferred (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : TextSince mem s' nm since := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨i, old, slot, called, waits⟩ := from_
  have clock : old.now.val ≤ (TcpLayerStepClock.effNow s now).val :=
    (inv.toRel.clock_inv.row_now_le i old slot).trans (by rw [TcpLayerStepClock.effNow_val]; omega)
  obtain ⟨row, slot', shape⟩ := (RowsRel.of_deferred laws run).forth i old slot
  obtain ⟨_, held, same⟩ := (HoldersKept.of_deferred laws run).back i row slot'
  obtain rfl := SlotSome.unique slot held
  refine ⟨i, row, slot', (same.id_eq i).trans called, ?_⟩
  rcases shape with rfl | ⟨_, _, arm, rfl⟩
  · exact waits
  · refine ⟨?_, TcpLayerTopTimersChosen.deferRow_textWaitsFrom arm clock waits.waits⟩
    obtain ⟨_, again, shape⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields _ _ _ _ old _ _
    obtain rfl := Library.ok_inj (again.symm.trans arm)
    rcases shape with rfl | ⟨-, -, _, _, rfl, -⟩ <;> exact waits.una_since

end TcpTop
