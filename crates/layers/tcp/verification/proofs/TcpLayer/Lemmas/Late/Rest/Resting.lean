import TcpLayer.Lemmas.Late.Rest.Tick
import TcpLayer.Lemmas.Late.Window.Timed

/-! # Text that rests after a step of its row

`Resting old row`: text that rests in `row` rested in `old`, and it waits from the same time. `Carried` leaves out a row
whose timer the step may have started (`Timed`). Both are relations of rows alone and go from step to step. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {a b c old row : conn.Conn B E}

/-- Text that has waited since some time in `old` has waited since then in `row`. -/
def TimeKept (old row : conn.Conn B E) : Prop := ∀ since, TextFrom old since → TextFrom row since

theorem TimeKept.refl (row : conn.Conn B E) : TimeKept row row := fun _ => id

theorem TimeKept.trans (first : TimeKept a b) (second : TimeKept b c) : TimeKept a c :=
  fun since waits => second since (first since waits)

/-- The row at a later time. -/
theorem TimeKept.of_clock {now : U64} (later : row.now.val ≤ now.val) : TimeKept row { row with now } :=
  fun _ waits => waits.of_frame id later

/-- `row` is `old` but for what neither the send side nor the wait reads. -/
structure SameSend (old row : conn.Conn B E) : Prop where
  state : row.incarnation.state = old.incarnation.state := by rfl
  send : row.incarnation.send = old.incarnation.send := by rfl
  buffer : row.send_buffer = old.send_buffer := by rfl
  sacked : row.sacked = old.sacked := by rfl
  kept : TimeKept old row

theorem SameSend.refl (row : conn.Conn B E) : SameSend row row := { kept := .refl row }

theorem SameSend.trans (first : SameSend a b) (second : SameSend b c) : SameSend a c where
  state := second.state.trans first.state
  send := second.send.trans first.send
  buffer := second.buffer.trans first.buffer
  sacked := second.sacked.trans first.sacked
  kept := first.kept.trans second.kept

def Resting (old row : conn.Conn B E) : Prop := TextRests row → TextRests old ∧ TimeKept old row

theorem SameSend.resting (same : SameSend old row) : Resting old row := fun rests =>
  ⟨rests.of_same same.state.symm same.send.symm same.buffer.symm, same.kept⟩

theorem Resting.refl (row : conn.Conn B E) : Resting row row := (SameSend.refl row).resting

theorem Resting.trans (first : Resting a b) (second : Resting b c) : Resting a c := fun rests =>
  have ⟨mid, late⟩ := second rests
  have ⟨start, early⟩ := first mid
  ⟨start, early.trans late⟩

theorem Resting.of_not (shut : ¬ TcpEffect.Opened row.incarnation.state) : Resting old row :=
  fun rests => (shut rests.opened).elim

theorem Resting.of_closed (closed : row.incarnation.state = .Closed) : Resting old row :=
  .of_not (by simp [TcpEffect.Opened, closed])

theorem Resting.of_tick {iR iM eR eM} {now : U64} (run : output.Conn.tick iR iM eR eM old now = ok row) :
    Resting old row := fun rests =>
  (tick_rests run (.inr rests.una)).elim (fun ended => (ended.not_opened rests.opened).elim) fun ⟨frame, waits⟩ =>
    ⟨frame.rests rests, fun since from_ => ⟨frame.una_since ▸ from_.una_since, waits rests since from_.waits⟩⟩

def Carried (old row : conn.Conn B E) : Prop := TextRests row → Timed row ∨ (TextRests old ∧ TimeKept old row)

theorem Resting.carried (kept : Resting old row) : Carried old row := .inr ∘ kept

theorem Resting.then (first : Resting a b) (second : Carried b c) : Carried a c := fun rests =>
  (second rests).imp_right fun ⟨mid, late⟩ => have ⟨start, early⟩ := first mid; ⟨start, early.trans late⟩

theorem Carried.of_waited (still : TcpEffect.waitedRow row = row) : Carried old row := fun rests =>
  .inl (.of_waited still rests)

end TcpLayerLate
