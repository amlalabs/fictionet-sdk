import FictionetLayerTcp.Groups.Tcp_choose_rows_cold_loop
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! Read one iteration of `Tcp.choose_rows_cold_loop` through its translation.

While a reply may go, a row that waits for one is passed over (`coldNext`). Any
other row is offered (`coldOffer`). -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
  (reply : Bool) (count at_ seen : Usize)

/-- The walk goes on from `s` with the row after `at_`. -/
def Tcp.coldNext : Result (Option (Usize × Usize) × Tcp M Bf Rn Rw Ow) := do
  let seen1 ← seen + 1#usize
  let at1 ← at_ + 1#usize
  if at1 = count then Tcp.choose_rows_cold_loop mem s now reply count 0#usize seen1
  else Tcp.choose_rows_cold_loop mem s now reply count at1 seen1

/-- The walk offers the row at `at_`, and once more when that moved its abort reset. -/
def Tcp.coldOffer : Result (Option (Usize × Usize) × Tcp M Bf Rn Rw Ow) := do
  let (o, self1) ← Tcp.offer mem s at_ now
  match o with
  | none => Tcp.coldNext mem self1 now reply count at_ seen
  | some len =>
    match self1.prepared with
    | .Nothing => ok (none, self1)
    | .Reset =>
      let (o1, self2) ← Tcp.offer mem { self1 with prepared := .Nothing } at_ now
      match o1 with
      | none => Tcp.coldNext mem self2 now reply count at_ seen
      | some len1 =>
        match self2.prepared with
        | .Nothing => Tcp.coldNext mem self2 now reply count at_ seen
        | .Reset => Tcp.coldNext mem { self2 with prepared := .Nothing } now reply count at_ seen
        | .Row row => ok (some (row, len1), self2)
    | .Row row => ok (some (row, len), self1)

theorem Tcp.choose_rows_cold_loop_eq :
    fictionet_layer_tcp.Tcp.choose_rows_cold_loop mem s now reply count at_ seen =
      if seen < count then do
        let waits ← if reply then Tcp.row_waits mem s at_ else ok false
        if waits then Tcp.coldNext mem s now reply count at_ seen
        else Tcp.coldOffer mem s now reply count at_ seen
      else ok (none, s) := by
  rw [fictionet_layer_tcp.Tcp.choose_rows_cold_loop]
  cases reply <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> rfl

variable {mem s now reply count at_ seen} {r : Option (Usize × Usize) × Tcp M Bf Rn Rw Ow}

/-- A round passes the row over, because it waits for a reply and one may go, or it offers the row. -/
theorem Tcp.cold_round (inside : seen < count)
    (run : fictionet_layer_tcp.Tcp.choose_rows_cold_loop mem s now reply count at_ seen = ok r) :
    (reply = true ∧ Tcp.row_waits mem s at_ = ok true) ∧ Tcp.coldNext mem s now reply count at_ seen = ok r ∨
      (reply = true → Tcp.row_waits mem s at_ = ok false) ∧ Tcp.coldOffer mem s now reply count at_ seen = ok r := by
  rw [Tcp.choose_rows_cold_loop_eq, ite_eq_left inside] at run
  obtain ⟨waits, asked, run⟩ := Library.bind_ok_inv run
  cases waits with
  | false => exact .inr ⟨fun may => by simpa [may] using asked, run⟩
  | true =>
    cases reply with
    | false => simp at asked
    | true => exact .inl ⟨⟨rfl, asked⟩, run⟩

/-- The next round is at the next row, the first one after the last. -/
theorem Tcp.coldNext_run (run : Tcp.coldNext mem s now reply count at_ seen = ok r) :
    ∃ seen1 next : Usize, seen1.val = seen.val + 1 ∧
      next.val = (if at_.val + 1 = count.val then 0 else at_.val + 1) ∧
      fictionet_layer_tcp.Tcp.choose_rows_cold_loop mem s now reply count next seen1 = ok r := by
  obtain ⟨seen1, more, run⟩ := Library.bind_ok_inv run
  obtain ⟨at1, plus, run⟩ := Library.bind_ok_inv run
  have after : at1.val = at_.val + 1 := TcpLayerArrive.add_ok _ _ _ plus
  refine ⟨seen1, if at1 = count then 0#usize else at1, TcpLayerArrive.add_ok _ _ _ more, ?_, ?_⟩
  · simp only [UScalar.eq_equiv, after]; split <;> simp [after]
  · split at run <;> rename_i last <;> simp only [last, ↓reduceIte] <;> exact run

end TcpEffect
