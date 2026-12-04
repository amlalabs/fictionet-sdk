import RestsOnFoundations
import TimersSpec.Satisfiable

/-! The release theorems of the library `rfcTimers`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  TimersSpec.Satisfiable.generic_satisfiable
  TimersSpec.Satisfiable.row_satisfiable
