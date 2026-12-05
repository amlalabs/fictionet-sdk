import FictionetLayerUdp

/-! # Effect of `Queue::clear`

`clear` empties a queue: no entry, the start and the next data place at
zero, and no fragment of a datagram under way. The only proof that unfolds
`Queue.clear`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpQueue

variable {M P : Type}

/-- The queue `q` emptied. -/
def cleared (q : Queue M P) : Queue M P :=
  { q with start := 0#usize, len := 0#usize, tail := 0#usize, fragment := none }

section
variable (q : Queue M P)
@[simp] theorem cleared_meta : (cleared q).meta = q.meta := rfl
@[simp] theorem cleared_payload : (cleared q).payload = q.payload := rfl
@[simp] theorem cleared_start : (cleared q).start = 0#usize := rfl
@[simp] theorem cleared_len : (cleared q).len = 0#usize := rfl
@[simp] theorem cleared_tail : (cleared q).tail = 0#usize := rfl
@[simp] theorem cleared_fragment : (cleared q).fragment = none := rfl
end

/-- `clear` answers `cleared`. -/
theorem clear_eq (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) :
    Queue.clear refM mutM refP mutP q = ok (cleared q) := by
  unfold Queue.clear cleared
  rfl

end UdpQueue
