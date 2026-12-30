import DnsEncReturnsData
import DnsEncCheckLoop

/-! # `Message::emitter` returns on any message

The checks of a message go over its questions and records once. Every name and all
data in them may be any octets of the caller, so the checks either accept the message
or name its fault, and they always return. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncReturns

@[step]
theorem option_code_returns (high low : U8) : dns_message.check_option_code high low ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_option_code
  step*

@[step]
theorem check_options_loop_returns (bytes : Slice U8) (stop place : Usize) :
    dns_message.check_options_loop bytes stop place ⦃ fun _ => True ⦄ := by
  rw [dns_message.check_options_loop]
  step*
termination_by stop.val - place.val
decreasing_by scalar_tac

@[step]
theorem check_type_returns (kind : U16) : dns_message.check_type kind ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_type
  step*

@[step]
theorem sig0_returns (record : dns_message.Record) (bytes : Slice U8) :
    dns_message.sig0 record bytes ⦃ fun _ => True ⦄ := by
  unfold dns_message.sig0
  step*

@[step]
theorem sender_record_returns (record : dns_message.Record) (part : dns_message.Section) (seen : dns_message.Seen)
    (bytes : Slice U8) :
    dns_message.sender_record record part seen bytes ⦃ fun _ => True ⦄ := by
  unfold dns_message.sender_record dns_message.check_options
  cases part <;> simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte] <;> step*

@[step]
theorem check_record_returns (record : dns_message.Record) (part : dns_message.Section) (seen : dns_message.Seen)
    (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.check_record record part seen bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_record
  cases part <;> simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte] <;> step*

@[step]
theorem check_rcode_returns (flags : U16) (seen : dns_message.Seen) :
    dns_message.check_rcode flags seen ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_rcode
  cases seen.opt <;> simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte] <;> step*

@[step]
theorem check_records_loop_returns (records : Slice dns_message.Record) (i : Nat) (part : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (chains : dns_message.Chains)
    (valid : core.result.Result Unit dns_message.Error) :
    dns_message.check_records_loop ⟨records, i⟩ part seen bytes chains valid ⦃ fun _ => True ⦄ := by
  rw [dns_message.check_records_loop]
  by_cases inside : i < records.val.length
  · rw [DnsEncCheck.next_some_l records i inside]
    step*
  · rw [DnsEncCheck.next_none_l records i inside]
    step*
termination_by records.val.length - i

@[step]
theorem check_records_returns (records : Slice dns_message.Record) (part : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.check_records records part seen bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_records
  rw [DnsEncCheck.into_iter_l, bind_ok]
  step*

@[step]
theorem no_size_returns (outcome : core.result.Result Usize dns_message.Error) :
    core.result.Result.map dns_message.check_questions.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeTuple
      outcome () ⦃ fun _ => True ⦄ := by
  cases outcome <;> simp [core.result.Result.map,
    dns_message.check_questions.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeTuple.call_once]

@[step]
theorem check_questions_loop_returns (questions : Slice dns_message.Question) (i : Nat) (bytes : Slice U8)
    (chains : dns_message.Chains) (valid : core.result.Result Unit dns_message.Error) :
    dns_message.check_questions_loop ⟨questions, i⟩ bytes chains valid ⦃ fun _ => True ⦄ := by
  rw [dns_message.check_questions_loop]
  by_cases inside : i < questions.val.length
  · rw [DnsEncCheck.next_some_l questions i inside]
    step*
  · rw [DnsEncCheck.next_none_l questions i inside]
    step*
termination_by questions.val.length - i

@[step]
theorem check_questions_returns (questions : Slice dns_message.Question) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.check_questions questions bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_questions
  rw [DnsEncCheck.into_iter_l, bind_ok]
  step*

@[step]
theorem section_count_returns (entries : Usize) : dns_message.section_count entries ⦃ fun _ => True ⦄ := by
  unfold dns_message.section_count
  step*

@[step]
theorem check_opcode_returns (flags : U16) (questions : Usize) :
    dns_message.check_opcode flags questions ⦃ fun _ => True ⦄ := by
  unfold dns_message.check_opcode
  step*

@[step]
theorem header_returns (id flags questions answers authorities additionals : U16) :
    dns_message.Header.new id flags questions answers authorities additionals ⦃ fun _ => True ⦄ := by
  unfold dns_message.Header.new fictionet_pz.byteorder.U16.new
  step*

@[step]
theorem cursor_new_returns (start stop : Usize) :
    dns_message.Cursor.new start stop ⦃ fun cursor => cursor.size.val = 0 ⦄ := by
  rw [DnsEncName.cursor_new_eq]
  simp [DnsEncEmit.freshCur]

@[step]
theorem pieces_new_returns (header : dns_message.Header) :
    dns_message.Pieces.new header ⦃ fun pieces => pieces.part = .Start ∧ pieces.cursor.size.val = 0 ⦄ := by
  unfold dns_message.Pieces.new
  step*

/-- `emitter` returns. The writer it gives has written nothing yet. -/
theorem emitter_returns (message : dns_message.Message) (bytes : Slice U8) (scratch : dns_message.Scratch) :
    dns_message.Message.emitter message bytes scratch ⦃ made _ => ∀ writer, made = .Ok writer →
      writer.current = none ∧ writer.pieces.part = .Start ∧ writer.pieces.cursor.size.val = 0 ⦄ := by
  unfold dns_message.Message.emitter dns_message.Seen.new dns_message.Chains.build
  step*

end DnsEncReturns
