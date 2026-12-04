import RestsOnFoundations
import Driver
import CodecMeaning.DriverWork

/-! The release theorems of the library `codec`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  CodecInputProofs.pull_refines
  CodecMeaning.Work.chunk_refines
