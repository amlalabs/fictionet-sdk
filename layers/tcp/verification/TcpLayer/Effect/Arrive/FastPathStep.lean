import FictionetLayerTcp
import TcpLayer.Lemmas.Walk

/-! # Two steps the fast receive paths share

`arrive_open` and the header prediction are read bind by bind. `rowRead` finds the row a bind reads, and
`stamps_step` reads the bind that takes a segment's timestamps, which leaves the receive side as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Lean Elab Tactic Meta in
/-- The row that `operation` reads. -/
def rowRead (operation : Expr) : TacticM Term := do
  let context ← getLCtx
  let reads := (collectFVars {} operation).fvarIds.filterMap context.find?
  let some read := reads.find? (·.type.isAppOf ``fictionet_layer_tcp.conn.Conn)
    | throwError "the step reads no row"
  Term.exprToSyntax read.toExpr

/-- Reads the bind of `run` that takes the timestamps for `row`. -/
macro "stamps_step " run:ident " of " row:term : tactic => `(tactic| (
  obtain ⟨⟨_, receiving, _⟩, taken, $run⟩ := Library.bind_ok_inv $run
  have same : receiving = ($row).incarnation.recv := by
    clear $run
    rcases TcpLayerWalk.ite_cases taken with ⟨_, taken⟩ | ⟨_, taken⟩
    · split at taken
      · exact (congrArg (·.2.1) (Library.ok_inj taken)).symm
      · obtain ⟨_, _⟩ := ‹U32 × U32›
        obtain ⟨⟨_, _⟩, _, taken⟩ := Library.bind_ok_inv taken
        exact (congrArg (·.2.1) (Library.ok_inj taken)).symm
    · exact (congrArg (·.2.1) (Library.ok_inj taken)).symm
  subst same))

end TcpEffect
