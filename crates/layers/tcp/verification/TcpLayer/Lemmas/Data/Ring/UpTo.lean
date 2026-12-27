import Library

/-! # How many bytes a ring call takes

Several calls in `ring.rs` take `count` bytes, or the room left when `count`
does not fit: `if count < room { count } else { room }`. `upTo count room`
is that number; `upTo_ok` is the step as the translation writes it, and
`upTo_of` reads a run of it. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

/-- `count`, or `room` when `count` does not fit. -/
def upTo (count room : Usize) : Usize := if count < room then count else room

theorem upTo_ok (count room : Usize) :
    (if count < room then ok count else ok room : Result Usize) = ok (upTo count room) := by
  unfold upTo; split <;> rfl

theorem upTo_of {count room c : Usize}
    (run : (if count < room then ok count else ok room : Result Usize) = ok c) :
    upTo count room = c :=
  Library.ok_inj ((upTo_ok count room).symm.trans run)

theorem upTo_val (count room : Usize) : (upTo count room).val = min count.val room.val := by
  unfold upTo
  split
  · rename_i h; have : count.val < room.val := h; omega
  · rename_i h; have : ¬ count.val < room.val := h; omega

end TcpEffect
