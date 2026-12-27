import FictionetLayerTcp

/-! # `Conn::idle_on`, the one place proofs read it

`idle_on` answers whether keep-alives or the user timeout are on: the row's
`idle` field read as a flag (`idleOn`). `idle_on_eq` is the only proof that
unfolds `alive.Conn.idle_on`; proofs use it, or the four lemmas below that
turn the answer into the field's value and back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerIdleOn

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row keeps its idle state: `idle` is `On`. -/
def idleOn (row : conn.Conn B E) : Bool :=
  match row.incarnation.idle with
  | .Off => false
  | .On => true

/-- The effect lemma of `Conn::idle_on`: it answers `idleOn` and changes nothing. -/
theorem idle_on_eq (row : conn.Conn B E) : alive.Conn.idle_on iR iM eR eM row = ok (idleOn row) := by
  unfold alive.Conn.idle_on idleOn
  cases row.incarnation.idle <;> rfl

theorem idle_on_of_on {row : conn.Conn B E} (h : row.incarnation.idle = .On) :
    alive.Conn.idle_on iR iM eR eM row = ok true := by
  rw [idle_on_eq]; unfold idleOn; rw [h]

theorem idle_on_of_off {row : conn.Conn B E} (h : row.incarnation.idle = .Off) :
    alive.Conn.idle_on iR iM eR eM row = ok false := by
  rw [idle_on_eq]; unfold idleOn; rw [h]

/-- When `idle_on` answers `true`, the row's `idle` is `On`. -/
theorem on_of_idle_on {row : conn.Conn B E} (h : alive.Conn.idle_on iR iM eR eM row = ok true) :
    row.incarnation.idle = .On := by
  cases hi : row.incarnation.idle with
  | On => rfl
  | Off => rw [idle_on_of_off iR iM eR eM hi] at h; simp at h

/-- When `idle_on` answers `false`, the row's `idle` is `Off`. -/
theorem off_of_idle_on {row : conn.Conn B E} (h : alive.Conn.idle_on iR iM eR eM row = ok false) :
    row.incarnation.idle = .Off := by
  cases hi : row.incarnation.idle with
  | Off => rfl
  | On => rw [idle_on_of_on iR iM eR eM hi] at h; simp at h

end TcpLayerIdleOn
