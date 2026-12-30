import RestsOnFoundations
import Entropy
import Queue
import ReceiveBufferProofs.AllPositions
import Timers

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
  ReceiveBufferProofs.obligations
  ReceiveBufferProofs.all_positions
  TimersProofs.timers_refines
