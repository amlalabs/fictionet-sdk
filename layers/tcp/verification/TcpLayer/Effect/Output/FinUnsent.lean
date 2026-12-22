import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import FictionetLayerTcp.Groups.output_Planned
import FictionetLayerTcp.Groups.output_Conn_waits

/-! # `Conn::fin_unsent`, the one place proofs read it

`fin_unsent` answers whether this end's FIN is still to go: queued by CLOSE,
or sent with SND.NXT at or below it (pulled back by a retransmission
timeout).

`finUnsent` is that answer as a function of the row, and `fin_unsent_eq`
states the run. This is the only file that unfolds `output.Conn.fin_unsent`.

`waitsWith row unsent` says that something is still to go from SND.NXT on,
text (`unsent` octets of it) or the FIN. The planners and the timers read it
in the same steps, stated here once: `waits_step_eq`, `held_or_nothing_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- This end's FIN is still to go: queued, or sent at `at` with SND.NXT at or
below `at`. -/
def finUnsent {B E : Type} (row : conn.Conn B E) : Bool :=
  match row.incarnation.send.fin with
  | .None => false
  | .Queued => true
  | .Sent at_ => decide (row.incarnation.send.next ≤ at_)

/-- The effect lemma of `fin_unsent`, the only proof that unfolds it. -/
theorem fin_unsent_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.fin_unsent bR bM eR eM row = ok (finUnsent row) := by
  unfold output.Conn.fin_unsent finUnsent
  cases row.incarnation.send.fin <;> rfl

/-- Something is still to go from SND.NXT on: `unsent` octets of text, or the
FIN. -/
def waitsWith {B E : Type} (row : conn.Conn B E) (unsent : U64) : Bool :=
  decide (unsent > 0#u64) || finUnsent row

/-- The step that reads whether something waits, when `unsent` is known. -/
theorem waits_step_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (unsent : U64) :
    (if unsent > 0#u64 then ok true else output.Conn.fin_unsent bR bM eR eM row) =
      ok (waitsWith row unsent) := by
  unfold waitsWith
  by_cases pos : unsent > 0#u64
  · simp only [pos, ↓reduceIte, decide_true, Bool.true_or]
  · simp only [pos, ↓reduceIte, decide_false, Bool.false_or, fin_unsent_eq]

/-- The last step of the planners: held when something waits, else nothing. -/
theorem held_or_nothing_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (unsent : U64) :
    (if unsent > 0#u64 then ok output.Planned.Held
      else do
        let b ← output.Conn.fin_unsent bR bM eR eM row
        if b then ok output.Planned.Held else ok output.Planned.Nothing) =
      ok (if waitsWith row unsent then output.Planned.Held else output.Planned.Nothing) := by
  unfold waitsWith
  by_cases pos : unsent > 0#u64
  · simp only [pos, ↓reduceIte, decide_true, Bool.true_or]
  · simp only [pos, ↓reduceIte, decide_false, Bool.false_or, fin_unsent_eq, bind_ok]
    cases finUnsent row <;> rfl

/-- A planner that holds or rests sends no segment. -/
theorem held_or_nothing_ne_segment {B E : Type} {row : conn.Conn B E} {unsent : U64} {p : output.Plan} :
    (if waitsWith row unsent then output.Planned.Held else output.Planned.Nothing) ≠ .Segment p := by
  cases waitsWith row unsent <;> exact fun h => by cases h

/-- Unsent text waits. -/
theorem waitsWith_of_pos {B E : Type} {row : conn.Conn B E} {unsent : U64} (pos : unsent > 0#u64) :
    waitsWith row unsent = true := by
  simp only [waitsWith, pos, decide_true, Bool.true_or]

/-- Nothing waits: no text and no FIN. -/
theorem waitsWith_eq_false {B E : Type} {row : conn.Conn B E} {unsent : U64} :
    waitsWith row unsent = false ↔ unsent = 0#u64 ∧ finUnsent row = false := by
  simp only [waitsWith, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · apply UScalar.eq_of_val_eq
    have : ¬ 0 < unsent.val := h
    show unsent.val = 0
    omega
  · rw [h]; exact Nat.lt_irrefl 0

/-- With no FIN only text waits. -/
theorem waitsWith_of_fin_none {B E : Type} {row : conn.Conn B E} {unsent : U64}
    (none : row.incarnation.send.fin = .None) :
    waitsWith row unsent = decide (unsent > 0#u64) := by
  unfold waitsWith finUnsent
  rw [none, Bool.or_false]

/-- No FIN: nothing of it is still to go. -/
theorem finUnsent_none {B E : Type} (row : conn.Conn B E)
    (none : row.incarnation.send.fin = .None) : finUnsent row = false := by
  unfold finUnsent
  rw [none]

/-- A queued FIN is still to go. -/
theorem finUnsent_queued {B E : Type} (row : conn.Conn B E)
    (queued : row.incarnation.send.fin = .Queued) : finUnsent row = true := by
  unfold finUnsent
  rw [queued]

/-- A queued FIN waits, with or without text before it. -/
theorem waitsWith_of_queued {B E : Type} {row : conn.Conn B E} {unsent : U64}
    (queued : row.incarnation.send.fin = .Queued) : waitsWith row unsent = true := by
  rw [waitsWith, finUnsent_queued row queued, Bool.or_true]

/-- A FIN still to go was queued or sent. -/
theorem fin_ne_none_of_finUnsent {B E : Type} (row : conn.Conn B E)
    (unsent : finUnsent row = true) : row.incarnation.send.fin ≠ .None := by
  intro none
  rw [finUnsent_none row none] at unsent
  cases unsent

end TcpEffect
