module
public import StreamsProofs.Top.Over
public import StreamsProofs.Top.Pipe
import all FictionetInterfaceStreams.Groups.pipe_Status_Insts_Fictionet_interface_streamsOverEnding_ended
@[expose] public section

/-! # Effect lemma for `pipe.Status.ended` -/

open Aeneas Aeneas.Std Result fictionet_interface_streams

namespace Http1EngineOverPipe

/-- Exact equation for `pipe.Status`'s `OverEnding.ended`. -/
theorem status_ended_eq (info : pipe.Status) :
    pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended info =
      ok (match info.ending with | .Open => false | .Ended => true) := by
  unfold pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended
  cases info.ending <;> rfl

/-- `Over`'s reading of `pipe.Status`'s end agrees with the pipe's. -/
theorem ends_eq : Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding =
    Streams.Pipe.Ends := by
  funext info
  apply propext
  unfold Streams.Over.Ends Streams.Pipe.Ends
  show pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended info = ok true ↔ _
  rw [status_ended_eq]
  cases info.ending <;> simp

end Http1EngineOverPipe
