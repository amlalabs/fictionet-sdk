import QpackProperties.Wire
import QpackProperties.Satisfiable
import QpackProperties.Progress
import QpackProperties.Delivery

/-! The properties of the QPACK spec by itself, and the axioms each main
theorem rests on (no `sorryAx`). -/

#print axioms Qpack.Properties.Exchange.exchange_satisfies
#print axioms Qpack.Properties.DoNothing.no_ack_incomplete
#print axioms Qpack.Properties.DoNothing.no_ack_after_resume_incomplete
#print axioms Qpack.Properties.DoNothing.no_cancel_incomplete
#print axioms Qpack.Properties.DoNothing.held_incomplete
#print axioms Qpack.Properties.DoNothing.section_result_forced
#print axioms Qpack.Properties.DoNothing.section_not_empty
#print axioms Qpack.Properties.parseEncoderInstr_encode
#print axioms Qpack.Properties.parseDecoderInstr_encode
#print axioms Qpack.Properties.parseRep_encode
#print axioms Qpack.Properties.prefixOctets_encodePrefix
#print axioms Qpack.Properties.encoderInstrOctets_unique
#print axioms Qpack.Properties.decoderInstrOctets_unique
#print axioms Qpack.Properties.repOctets_unique
#print axioms Qpack.Properties.readInt_iff
#print axioms Qpack.Properties.readStr_iff
#print axioms Qpack.Properties.decodeRequiredInsertCount_encode
#print axioms Qpack.Properties.Progress.decoder_never_stuck
#print axioms Qpack.Properties.Progress.encoder_never_stuck
#print axioms Qpack.Properties.Progress.reduced_blocked_limit_stuck
#print axioms Qpack.Properties.Progress.decoder_settles
#print axioms Qpack.Properties.Progress.resume_when_inserts_arrive
#print axioms Qpack.Properties.Progress.encoded_ric_le_inserts
#print axioms Qpack.Properties.Progress.instruction_insertCount
#print axioms Qpack.Properties.Delivery.section_delivered
#print axioms Qpack.Properties.Delivery.delivered_after_trace
#print axioms Qpack.Properties.Delivery.size_le_capacity
#print axioms Qpack.Properties.Delivery.section_delivered_covers
#print axioms Qpack.Properties.parseDecoderInstr_iff
#print axioms Qpack.Properties.parseEncoderInstr_iff
#print axioms Qpack.Properties.parseRep_iff
