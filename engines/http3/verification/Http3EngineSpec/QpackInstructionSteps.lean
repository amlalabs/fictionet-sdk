import Http3EngineSpec.QpackRefinement
import Http3EngineSpec.CriticalRoutingRun

namespace Http3Engine.Refinement

theorem encoder_stream_failure {limits : Qpack.Limits} {maximum : Nat} {table : Qpack.DynTable}
    {bytes : Bytes} {instruction : EncoderInstr}
    (parsed : Qpack.parseEncoderInstr limits bytes = .ok (instruction, []))
    (failed : Qpack.applyEncoderInstr maximum table instruction = none) :
    Qpack.processEncoderStream limits maximum table bytes = .error Qpack.encoderStreamError := by
  cases bytes with
  | nil => cases parsed
  | cons first rest =>
    simp [Qpack.processEncoderStream, Qpack.processEncoderStream.go, parsed, failed]

theorem decoder_stream_failure {limits : Qpack.Limits} {state : Qpack.EncoderState}
    {bytes : Bytes} {instruction : DecoderInstr}
    (parsed : Qpack.parseDecoderInstr limits bytes = .ok (instruction, []))
    (failed : Qpack.applyDecoderInstr state instruction = none) :
    Qpack.processDecoderStream limits state bytes = .error Qpack.decoderStreamError := by
  cases bytes with
  | nil => cases parsed
  | cons first rest =>
    simp [Qpack.processDecoderStream, Qpack.processDecoderStream.go, parsed, failed]

/-- The instruction updates exactly the projected table, leaving arbitrary
blocked-section/feedback state intact, or raises the protocol stream error. -/
def EncoderInstructionRefines (c : Config) (before : Connection) (instruction : EncoderInstr)
    (after : Connection) : Prop :=
  ∀ decoder : Qpack.DecoderState, ∀ policy : Qpack.DecoderPolicy,
    decoder.maxTableCapacity = (settingsValues c.localSettings).table →
    decoder.table = tableView before.qpack.decoding →
    (∃ next : Table,
      after = { before with qpack := { before.qpack with decoding := next } } ∧
      Qpack.DecoderStep (Qpack.Satisfiable.wide (Qpack.Satisfiable.encoderSize instruction)) policy
        decoder (.instruction (instruction.encode false false)) { decoder with table := tableView next }) ∨
    (after = connectionError before .encoderStream ∧
      Qpack.processEncoderStream (Qpack.Satisfiable.wide (Qpack.Satisfiable.encoderSize instruction))
        decoder.maxTableCapacity decoder.table (instruction.encode false false) = .error Qpack.encoderStreamError)

def DecoderInstructionRefines (before : Connection) (instruction : DecoderInstr)
    (after : Connection) : Prop :=
  (∃ next : QpackState, after = { before with qpack := next } ∧
    Qpack.EncoderStep (Qpack.Satisfiable.wide (Qpack.Satisfiable.decoderSize instruction))
      (encoderView before.peerSettings before.qpack) (.feedback instruction.encode)
      (encoderView before.peerSettings next)) ∨
  (after = connectionError before .decoderStream ∧
    Qpack.processDecoderStream (Qpack.Satisfiable.wide (Qpack.Satisfiable.decoderSize instruction))
      (encoderView before.peerSettings before.qpack) instruction.encode = .error Qpack.decoderStreamError)

theorem run_encoder_instruction_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (instruction : EncoderInstr) (source : ParserSource state id .encoder) :
    EncoderInstructionRefines c state instruction (receiveEncoder c state id instruction) := by
  obtain ⟨row, found, open_, kind⟩ := source
  have peer := run_encoder_routed execution found open_ kind
  have static : c.staticTable = normativeStaticTable := configuration.2.1
  intro decoder policy capacity table
  simp only [receiveEncoder, peer, ne_eq, not_true_eq_false, ite_false, static]
  cases applied : applyEncoder normativeStaticTable (settingsValues c.localSettings).table
      state.qpack.decoding instruction with
  | none =>
    apply Or.inr
    refine ⟨rfl, ?_⟩
    apply encoder_stream_failure (by simpa using Qpack.Satisfiable.encoder_reads instruction [])
    rw [capacity, table]
    exact (encoder_rejected _ _ _).mp applied
  | some next =>
    apply Or.inl
    exact ⟨next, rfl, encoder_accepted applied decoder capacity table policy⟩

theorem run_decoder_instruction_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (instruction : DecoderInstr) (source : ParserSource state id .decoder) :
    DecoderInstructionRefines state instruction (receiveDecoder state id instruction) := by
  obtain ⟨row, found, open_, kind⟩ := source
  have peer := run_decoder_routed execution found open_ kind
  simp only [DecoderInstructionRefines, receiveDecoder, peer, ne_eq, not_true_eq_false, ite_false]
  cases applied : applyDecoder state.qpack instruction with
  | none =>
    apply Or.inr
    refine ⟨rfl, ?_⟩
    apply decoder_stream_failure (by simpa using Qpack.Satisfiable.decoder_reads instruction [])
    exact (decoder_rejected _ _ _).mp applied
  | some next =>
    exact Or.inl ⟨next, rfl, decoder_accepted applied⟩

#print axioms encoder_stream_failure
#print axioms decoder_stream_failure
#print axioms run_encoder_instruction_refines
#print axioms run_decoder_instruction_refines

end Http3Engine.Refinement
