import Http3EngineSpec.Sections

namespace Http3Engine

theorem receiving_source_not_closed {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (closed : row.receivingOpen = false) :
    ¬ ReceivingSource state id := by
  rintro ⟨other, present, live⟩
  rw [found] at present
  cases present
  simp_all

theorem core_malformed_receiving {c : Config} {before after : Connection} {id : Nat} {fault : Fault}
    (step : CoreStep c before (.malformed id fault) after) : ReceivingSource before id := by
  cases step
  assumption

theorem step_malformed_receiving {c : Config} {before after : Connection} {id : Nat} {fault : Fault}
    (step : Step c before (.malformed id fault) after) : ReceivingSource before id := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result <;> first
      | exact core_malformed_receiving (by assumption)
      | contradiction
  · cases drain

/-- A cancelled receiving half cannot generate another admitted codec
fault, even while its row remains retained for sending or notifications. -/
theorem closed_malformed_not_step {c : Config} {state after : Connection} {id : Nat}
    {row : Stream} {fault : Fault} (found : state.streams id = some row)
    (closed : row.receivingOpen = false) : ¬ Step c state (.malformed id fault) after :=
  fun step => receiving_source_not_closed found closed (step_malformed_receiving step)

namespace Interface

theorem readNext_fault_source {a : Adapter} {c : Config} {state : Connection} {id other : Nat}
    {bytes rest : Bytes} {fault : Fault}
    (read : readNext a c state id bytes = .input (.malformed other fault) rest) :
    other = id ∧ ReceivingSource state id := by
  refine ⟨(readNext_codecFault read).1, ?_⟩
  unfold readNext at read
  split at read
  · cases read
  · rename_i row found
    split at read
    · cases read
    · rename_i live
      exact ⟨row, found, by simpa using live⟩

theorem finishInput_fault_source {state : Connection} {id other : Nat} {left : Bytes} {fault : Fault}
    (read : finishInput state id left = .malformed other fault) :
    other = id ∧ ReceivingSource state id := by
  refine ⟨(finishInput_codecFault read).1, ?_⟩
  unfold finishInput at read
  split at read
  · rename_i row found
    split at read
    · rename_i active
      simp only [Bool.and_eq_true] at active
      exact ⟨row, found, active.1.2⟩
    · cases read
  · cases read

/-- Classification and live-source provenance jointly admit the reader's
actual malformed event, for either permitted escalation choice. -/
theorem readNext_malformed_admitted {a : Adapter} {c : Config} {state : Connection} {id other : Nat}
    {bytes rest : Bytes} {fault : Fault}
    (read : readNext a c state id bytes = .input (.malformed other fault) rest) (escalate : Bool) :
    CoreStep c state (.malformed other fault) (faultResult c state other fault escalate) := by
  obtain ⟨rfl, valid⟩ := readNext_codecFault read
  exact .malformed state _ fault valid escalate (readNext_fault_source read).2

theorem finishInput_malformed_admitted {c : Config} {state : Connection} {id other : Nat}
    {left : Bytes} {fault : Fault}
    (read : finishInput state id left = .malformed other fault) (escalate : Bool) :
    CoreStep c state (.malformed other fault) (faultResult c state other fault escalate) := by
  obtain ⟨rfl, valid⟩ := finishInput_codecFault read
  exact .malformed state _ fault valid escalate (finishInput_fault_source read).2

namespace Sections

theorem ready_receiving_source {φ ψ : Type} {state : Connection} {cursor : Cursor φ ψ}
    (ready : Ready state cursor) : ReceivingSource state cursor.stream := by
  cases phase : cursor.phase with
  | required => exact (show ReceivingSource state cursor.stream ∧ SectionReady state cursor.stream by
      simpa only [Ready, phase] using ready).1
  | «prefix» =>
    obtain ⟨row, count, found, live, _⟩ := (show PrefixReady state cursor.stream none ⟨cursor.encoded, false, 0⟩ by
      simpa only [Ready, phase] using ready)
    exact ⟨row, found, live⟩
  | lines =>
    simp only [Ready, phase, lineHead] at ready
    cases found : state.streams cursor.stream with
    | none => simp [found] at ready
    | some row =>
      simp only [found, bind, Option.bind] at ready
      split at ready
      · cases ready
      · rename_i live
        exact ⟨row, found, by simpa using live⟩
  | complete | abandoned => simp [Ready, phase] at ready

/-- Every payload-parser delivery, faults included, comes from a live
receiving half. The required-count phase now checks this as explicitly as
the saved prefix and representation phases do. -/
theorem prepare_delivery_source {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (state : Connection) (cursor next : Cursor φ ψ) (input : Bytes) (count : Nat) (event : Event)
    (delivered : prepare frames sections config policy state cursor input = .deliver next count event) :
    ReceivingSource state cursor.stream := by
  unfold prepare at delivered
  split at delivered
  · cases delivered
  · split at delivered
    · cases delivered
    · rename_i ready
      exact ready_receiving_source (Classical.not_not.mp ready)

theorem prepare_fault_source {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (state : Connection) (cursor next : Cursor φ ψ) (input : Bytes) (count : Nat) (error : Fault)
    (delivered : prepare frames sections config policy state cursor input =
      .deliver next count (.malformed cursor.stream error)) :
    ReceivingSource state cursor.stream :=
  prepare_delivery_source frames sections config policy state cursor next input count _ delivered

/-- Regression: a section cursor retained across cancellation does not
consume or report another payload error, including before the first RIC. -/
theorem closed_cursor_waits {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (state : Connection) (cursor : Cursor φ ψ) (input : Bytes) (row : Stream)
    (found : state.streams cursor.stream = some row) (closed : row.receivingOpen = false) :
    prepare frames sections config policy state cursor input = .wait := by
  have notReady : ¬ Ready state cursor :=
    fun ready => receiving_source_not_closed found closed (ready_receiving_source ready)
  unfold prepare
  split <;> simp_all

/-- Concrete required-count cursor regression: retained input after this
row has stopped reading is left untouched, regardless of the offered bytes. -/
theorem stale_required_cursor_waits (input : Bytes) :
    prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference
      Examples.config Examples.adapter.policy
      (putStream Examples.waiting 0 { Examples.row with receivingOpen := false }) Examples.cursor input = .wait := by
  apply closed_cursor_waits _ _ _ _ _ _ _ { Examples.row with receivingOpen := false }
  · simp [Examples.cursor, putStream]
  · rfl

theorem finish_source {σ φ ψ : Type} (impl : Engine σ) (sections : Qpack.Streaming.Section.Reader ψ)
    (config : Config) (engine : σ) (cursor : Cursor φ ψ) (next : Ingress.Start σ (Cursor φ ψ))
    (finished : finish impl sections config engine cursor = some next) :
    ReceivingSource (impl.view engine) cursor.stream := by
  unfold finish at finished
  split at finished
  · cases finished
  · cases found : (impl.view engine).streams cursor.stream with
    | none => simp [found] at finished
    | some row =>
      simp only [found, bind, Option.bind] at finished
      split at finished
      · cases finished
      · rename_i live
        exact ⟨row, found, by simpa using live⟩

end Sections
end Interface

#print axioms step_malformed_receiving
#print axioms closed_malformed_not_step
#print axioms Interface.readNext_fault_source
#print axioms Interface.finishInput_fault_source
#print axioms Interface.readNext_malformed_admitted
#print axioms Interface.finishInput_malformed_admitted
#print axioms Interface.Sections.prepare_delivery_source
#print axioms Interface.Sections.prepare_fault_source
#print axioms Interface.Sections.closed_cursor_waits
#print axioms Interface.Sections.stale_required_cursor_waits
#print axioms Interface.Sections.finish_source

end Http3Engine
