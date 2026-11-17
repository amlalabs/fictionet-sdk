import Http3EngineSpec
import Http3Streaming

/-!
Bridges from actual incremental parser schedules to the HTTP engine's batch
reference. RFC 9114 sections 4.1 and 7.1; RFC 9204 section 4.5.
CompletedRun stores proof history. The live frame reader holds only a partial
integer, remaining length, and one bounded result. The live QPACK reader holds
one element. Neither bridge requires an implementation to concatenate input.
-/

namespace Http3Engine.Interface

theorem streamed_frame_read {chunk : Nat} {bytes : Bytes} {raw : Http3Spec.RawFrame}
    (run : Http3Spec.Streaming.FrameReader.CompletedRun chunk bytes raw)
    (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (found : s.streams id = some r) (reading : r.receivingOpen = true)
    (framed : r.kind.framed = true) (future : Bytes) :
    readNext a c s id (bytes ++ future) = .input (frameInput a c s id r raw) future := by
  have split := run.meaning future
  cases source : bytes ++ future with
  | nil => simp [source, Http3Spec.splitFrame, Http3Spec.decodeVarint] at split
  | cons first rest =>
    cases kind : r.kind <;> simp_all [Kind.framed, readNext]

/-- Streaming QPACK prefix and representation calls yield exactly the field
section used by the engine, including receiver policy and current table epoch. -/
theorem streamed_section_input {length : Nat} {header : Qpack.Interface.Prefix}
    {values : List Qpack.Rep} {bytes : Bytes} (a : Adapter)
    (run : Qpack.Streaming.Section.CompletedRun (a.sectionLimits length) length header values bytes)
    (c : Config) (s : Connection) (id : Nat) (r : Stream) (frame : Frame)
    (message : r.kind.message = true) (reading : r.receivingOpen = true)
    (placed : placementError c s r frame = none) :
    fieldInput a c s id r frame bytes =
      .frame id (frame.withSection (sectionOf (settingsValues c.localSettings).table
        s.qpack.decoding.insertCount header values))
        a.policy.rejectDuplicates a.policy.rejectExcess a.policy.repair := by
  have extent := run.extent
  have meaning := run.meaning
  rw [← extent] at meaning
  simp [fieldInput, message, reading, placed, meaning]

/-- Parser chunking cannot change the next complete engine event or its exact
unconsumed suffix. Partial DATA observations precede this ghost completion. -/
theorem streamed_frame_chunking {firstChunk secondChunk : Nat} {bytes : Bytes}
    {firstRaw secondRaw : Http3Spec.RawFrame}
    (first : Http3Spec.Streaming.FrameReader.CompletedRun firstChunk bytes firstRaw)
    (second : Http3Spec.Streaming.FrameReader.CompletedRun secondChunk bytes secondRaw)
    (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    frameInput a c s id r firstRaw = frameInput a c s id r secondRaw := by
  rw [first.chunking second]

namespace StreamingExamples

def request : Stream := { kind := .request, isLocal := false }
def state : Connection := putStream Examples.fresh 0 request

example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0
    [0x40, 0, 0x40, 3, 11, 22, 33, 7] =
      .input (frameInput ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0 request
        ⟨0, [11, 22, 33]⟩) [7] := by
  exact streamed_frame_read Http3Spec.Streaming.FrameReader.Examples.dataRun _ _ _ _ _
    (by simp [state, putStream]) rfl rfl [7]

/-- A truncated DATA body has no complete frame witness, while the incremental
reader may already have delivered a prefix. FIN still reports H3_FRAME_ERROR. -/
example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0 [0, 3, 11] = .more := by
  rfl

example : finishInput state 0 [0, 3, 11] = .malformed 0 ⟨.frame, .connection⟩ := by
  rfl

example : ¬ Nonempty (Http3Spec.Streaming.FrameReader.CompletedRun 2 [0, 3, 11] ⟨0, [11]⟩) := by
  rintro ⟨run⟩
  have impossible := run.meaning []
  change (none : Option (Http3Spec.RawFrame × Bytes)) = some _ at impossible
  cases impossible

end StreamingExamples

#print axioms streamed_frame_read
#print axioms streamed_section_input
#print axioms streamed_frame_chunking

end Http3Engine.Interface
