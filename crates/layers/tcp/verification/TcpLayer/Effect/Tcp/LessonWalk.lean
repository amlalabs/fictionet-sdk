import TcpLayer.Lemmas.Walk

/-! # Following the pending path lesson through a body

`walk_lesson` follows `run : body = ok (_, t)` to each return, where `lesson_return` reads
`t.too_big = s.too_big` off the state returned. -/

set_option autoImplicit false

-- Follow a successful bind or conditional until the returned TCP state
-- is explicit. At each helper that changes TCP, keep its field equality.
set_option hygiene false in
macro "lesson_return" : tactic => `(tactic| (
  have result := Library.ok_pair_inj run
  obtain ⟨-, rfl⟩ := result
  rfl))

set_option hygiene false in
macro "walk_lesson " step:tacticSeq : tactic => `(tactic| (
  repeat' (first
    | $step
    | with_reducible (have bound := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := bound); split_pairs
    | with_reducible (have arms := TcpLayerWalk.ite_cases run; rcases arms with ⟨-, run⟩ | ⟨-, run⟩)
    | (simp only [Std.uncurry_apply_pair] at run)
    | (have arms := TcpLayerWalk.ite_cases run; rcases arms with ⟨-, run⟩ | ⟨-, run⟩)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := bound); split_pairs
    | (split at run)
    | (dsimp only at run))))
