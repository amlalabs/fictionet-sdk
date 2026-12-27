import TcpLayer.Lemmas.Walk

/-! # One step of a walk through a translated call

`walk_step run` reads the operation at the head of `run : <block> = ok r`: a bind answered a value, a conditional took
a branch, or a match one of its arms. It fails at an exit. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

open Lean Elab Tactic Meta in
elab "walk_step " h:ident : tactic => withMainContext do
  let some (_, block, _) := (← getLocalDeclFromUserName h.getId).type.eq? | throwError "expected a run"
  let .const head _ := block.consumeMData.getAppFn | throwError "expected an operation"
  let run : Term := ⟨h.raw⟩
  if head == ``Bind.bind || head == ``Aeneas.Std.bind then
    evalTactic (← `(tactic| (
      obtain ⟨_, _, $h:ident⟩ := Library.bind_ok_inv $run
      split_pairs
      try simp only [uncurry_apply_pair] at $h:ident)))
  else if head == ``ite then
    evalTactic (← `(tactic| rcases TcpLayerWalk.ite_cases $run with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))
  else if ← isMatcher head then
    evalTactic (← `(tactic| split at $h:ident))
  else
    throwError "no step of a walk: {head}"
