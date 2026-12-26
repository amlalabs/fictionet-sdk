import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Wake.TextTimed

/-! # The walk of a poll that ends early keeps the time text waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

private theorem textFrom_heldRow (clock : U64) (row : conn.Conn Bf Rn) {since : Nat}
    (waits : TextFrom row since) : TextFrom (TcpEffect.heldRow clock row) since := by
  obtain ⟨_, _, _, later, shape, sooner⟩ := TcpEffect.heldRow_shape clock row
  rw [shape]
  exact waits.of_frame id (now := later) (persist := sooner.elim (·.symm ▸ le_rfl) (Nat.le_of_lt ·.2))

/-- `held_text_waits`, on every host. -/
theorem TextSince.of_held_text_waits (laws : TcpStorageLaws mem) {nm since : Nat} (from_ : TextSince mem s nm since)
    {now : U64} (run : Tcp.held_text_waits mem s now = ok s') : TextSince mem s' nm since := by
  obtain ⟨i, row, slot, called, waits⟩ := from_
  have rows := held_text_waits_rows laws
    (R := fun i old row => slotRecordId i row = slotRecordId i old ∧ (TextFrom old since → TextFrom row since))
    (fun _ _ => ⟨rfl, id⟩)
    (fun i row => ⟨(heldRow_holder _ row).id_eq i, textFrom_heldRow _ row⟩) run
  obtain ⟨row', slot', same, keeps⟩ := rows.forth i row slot
  exact ⟨i, row', slot', same.trans called, keeps waits⟩

/-- The call leaves no mark. -/
theorem held_text_waits_timed {now : U64} (run : Tcp.held_text_waits mem s now = ok s') : s'.text_untimed = false := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed timed => exact timed
  | walk => rfl

/-- A turn of the walk starts the wait of a row that owes a segment. -/
private theorem timed_heldRow (clock : U64) (row : conn.Conn Bf Rn) (rests : TextRests (TcpEffect.heldRow clock row)) :
    Timed (TcpEffect.heldRow clock row) := by
  unfold TcpEffect.heldRow at rests ⊢
  split at rests <;> rename_i owes
  · rw [ite_eq_left owes]; exact .of_waited (waitedRow_twice _) rests
  · rw [ite_eq_right owes]; exact fun _ _ owed => (owes owed).elim

/-- After the call the text of every row has its time. -/
theorem TextTimed.of_held_text_waits {laws : TcpStorageLaws mem} {config key cookieKey deviceMtu l h}
    (timed : TextTimed mem s) {now : U64} (run : Tcp.held_text_waits mem s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' l h) : TextTimed mem s' := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact timed
  | true =>
    refine .of_rows rel' fun _ i row slot rests => .inl ?_
    obtain ⟨old, _, rfl⟩ := (held_text_waits_walked laws untimed run).back i row slot
    exact timed_heldRow _ old rests

end TcpTop
