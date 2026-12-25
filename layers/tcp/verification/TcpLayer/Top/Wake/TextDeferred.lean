import TcpLayer.Lemmas.Timers.DeferRowWindow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.TextQuiet

/-! # Text that the layer below puts off keeps the time it waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- `deferred`, on a host with no row ahead of its clock. -/
theorem TextSince.of_put_off (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since)
    (behind : ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : TextSince mem s' nm since := by
  obtain ⟨i, old, slot, called, waits⟩ := from_
  have clock : old.now.val ≤ (TcpLayerStepClock.effNow s now).val :=
    (behind i old slot).trans (by rw [TcpLayerStepClock.effNow_val]; omega)
  obtain ⟨row, slot', shape⟩ := (RowsRel.of_deferred laws run).forth i old slot
  obtain ⟨_, held, same⟩ := (RunsKept.of_deferred laws run).back i row slot'
  obtain rfl := SlotSome.unique slot held
  refine ⟨i, row, slot', (same.id_eq i).trans called, ?_⟩
  rcases shape with rfl | ⟨_, _, arm, rfl⟩
  · exact waits
  · refine ⟨?_, TcpLayerTopTimersChosen.deferRow_textWaitsFrom arm clock waits.waits⟩
    obtain ⟨_, again, shape⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields _ _ _ _ old _ _
    obtain rfl := Library.ok_inj (again.symm.trans arm)
    rcases shape with rfl | ⟨-, -, _, _, rfl, -⟩ <;> exact waits.una_since

/-- `deferred`, by which the layer below puts the segment off. -/
theorem TextSince.of_deferred (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : TextSince mem s' nm since :=
  have ⟨_, _, inv, _⟩ := rel
  from_.of_put_off laws inv.toRel.clock_inv.row_now_le run

/-- `waiting_for_v6` and then `deferred`: the segment waits for a lookup. -/
theorem TextSince.of_waiting (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {marked : Tcp M Bf Rn Rw Ow} {token : U64}
    (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked)
    (defers : (tcpTakes mem).LayerInst.deferred marked now = ok s') : TextSince mem s' nm since := by
  obtain ⟨_, _, inv, _⟩ := rel
  have clock : marked.clock = s.clock := by
    rcases TcpEffect.waiting_v6_effect mem waits with rfl | ⟨_, _, _, -, rfl⟩ <;> rfl
  refine (from_.of_marked laws waits).of_put_off laws (fun i row slot => ?_) defers
  obtain ⟨old, prior, same⟩ := (RowsRel.of_marked laws (R := fun old row => row.now = old.now) (fun _ => rfl)
    (fun _ => rfl) waits).back i row slot
  rw [same, clock]
  exact inv.toRel.clock_inv.row_now_le i old prior

end TcpTop
