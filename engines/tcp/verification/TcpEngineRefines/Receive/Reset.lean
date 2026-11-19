import TcpEngineRefines.Receive.Text

/-! # Emptying the receive window (`clear_held`, `reset`)

The receive window as `TcpSpec.Tcb`'s `ready`, `rcvNext` and `held`
(`View/Window.lean`) after the two operations that drop text:

- `clear_held_refines`: `clear_held` drops the held text (`held = []`)
  and keeps the ready text and the next position. RFC 9293 section 3.10.7.4
  and the connection's end (`flush`, a return to LISTEN) clear the
  reassembly queue this way.
- `reset_refines`: `reset next` drops everything and puts the next
  position at `next` (a receive position, the spec's plus `2^32`): ready
  `[]`, held `[]`, `nextPos = next - 2^32`. `take_syn` and `flush` call it
  with the new or current RCV.NXT, so the spec's `rcvNext` is the one
  `next` stands for.

Both keep `Shape` and `RunsExact`. A window with no held count has an
empty held list (`heldList_length`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

theorem heldList_nil {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (h : w.held_count.val = 0) : heldList w = [] := by
  have := heldList_length w sh
  rw [h] at this
  exact List.eq_nil_of_length_eq_zero this

/-- `clear_held` drops the held text and keeps the ready text and the next
position. -/
theorem clear_held_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) :
    ∃ w', receive.Window.clear_held w = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = readyList w ∧ nextPos w' = nextPos w ∧ heldList w' = [] := by
  obtain ⟨w', hw, sh', re', hs, hr, hb, hc, -⟩ := clear_held_spec w sh re
  refine ⟨w', hw, sh', re', ?_, ?_, heldList_nil w' sh' hc⟩
  · unfold readyList; rw [hs, hr, hb]
  · unfold nextPos; rw [hs, hr]

/-- `reset next` empties the window at the next position `next`: no ready
text, no held text, and the spec's next position `next - 2^32`. -/
theorem reset_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (next : U64) (room : next.val + 2 * N.val < U64.max) :
    ∃ w', receive.Window.reset w next = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = [] ∧ nextPos w' = (next.val : Int) - 2 ^ 32 ∧ heldList w' = [] := by
  obtain ⟨w', hw, sh', re', hs, hr, hc⟩ := reset_spec w sh re next room
  refine ⟨w', hw, sh', re', ?_, ?_, heldList_nil w' sh' hc⟩
  · unfold readyList; rw [hr]; rfl
  · unfold nextPos; rw [hs, hr]; simp

#print axioms clear_held_refines
#print axioms reset_refines

end TcpEngineRefines
