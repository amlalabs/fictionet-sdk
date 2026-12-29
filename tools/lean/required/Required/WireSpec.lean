import RestsOnFoundations
import NetworkRefinement

/-! The release theorems of the library `wireSpec`, with a right run that its
rules let pass, and the wrong networks and runs that they refuse. Each rests on
Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetworkSpec.reference_refines
  NetworkSpec.positive_run
  NetworkSpec.eventually_disposed

#rests_on_foundations
  NetworkSpec.refusing_fails
  NetworkSpec.early_run_rejected
  NetworkSpec.wrong_port_rejected
  NetworkSpec.duplicate_pull_rejected
  NetworkSpec.rejected_run
