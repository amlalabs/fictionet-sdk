import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Seq.Sub0

/-! # `take_window` for an ACK that acknowledges nothing

The shrink by the octets acknowledged is by zero, so an open window that stays open is the one `record_window`
wrote. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem take_window_same (self : conn.Conn B E) (position una window : U64)
    (before : self.incarnation.send.window ≠ 0#u64)
    (after : (recordWindow self position una window).incarnation.send.window ≠ 0#u64) :
    arrive.Conn.take_window iR iM eR eM self position una una window =
      ok (waitedRow (recordWindow self position una window)) := by
  have update := record_window_eq iR iM eR eM self position una window
  refine (take_window_effect iR iM eR eM self position una una window _).mpr
    ⟨?_, by rw [closedSince_open fun _ => after]⟩
  cases newer : updateWindowNewer self position una with
  | true =>
    exact .matched update (by simp only [recordWindow, newer, ↓reduceIte])
      (by simp only [recordWindow, newer, ↓reduceIte])
  | false =>
    have kept : recordWindow self position una window =
        { self with
          incarnation.send := { self.incarnation.send with edge := offeredEdge self una window } } := by
      simp only [recordWindow, newer, Bool.false_eq_true, ↓reduceIte]
    rw [kept] at update ⊢
    by_cases same : self.incarnation.send.wl1 = position ∧ self.incarnation.send.wl2 = una
    · exact .matched update same.1 same.2
    · have diff : una - una = ok 0#u64 := by
        obtain ⟨d, run, value, -⟩ := Library.ok_of_spec (UScalar.sub_spec (x := una) (y := una) (Nat.le_refl _))
        rw [run]
        exact congrArg ok (UScalar.eq_of_val_eq (by rw [value]; simp))
      have sub0 : seq.sub0 self.incarnation.send.window 0#u64 = ok self.incarnation.send.window := by
        rw [sub0_eq]
        exact congrArg ok (UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; simp))
      exact .shrunk_nonzero update (Decidable.not_and_iff_or_not.mp same) diff sub0 before

end TcpEffect
