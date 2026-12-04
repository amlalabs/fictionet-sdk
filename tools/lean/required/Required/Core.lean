import RestsOnFoundations
import Entropy
import Queue
import Timers
import Pool

/-! The release theorems of the library `core`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  EntropyProofs.stream_obligations
  QueueProofs.new_spec
  QueueProofs.vacant_slot
  QueueProofs.push_spec
  QueueProofs.pop_spec
  QueueProofs.front_mut_spec
  QueueProofs.discard_spec
  QueueProofs.move_to_back_spec
  TimersProofs.timers_refines
  PoolProofs.laws
  PoolProofs.new_spec
  PoolProofs.kept_handle
