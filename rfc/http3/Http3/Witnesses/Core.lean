import Http3.Facts.MessagePart
import Http3.Facts.Progress
import Http3.Facts.Wire
import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures
import Qpack.Witnesses.Fixtures

section

/-! The properties of the HTTP/3 spec by itself, and the axioms each main
theorem rests on (no `sorryAx`). -/

#print axioms Http3Spec.Properties.Exchange.exchange_satisfies
#print axioms Http3Spec.Properties.DoNothing.initial_not_started
#print axioms Http3Spec.Properties.DoNothing.idle_endpoint
#print axioms Http3Spec.Properties.DoNothing.fin_without_message
#print axioms Http3Spec.Properties.DoNothing.never_closed
#print axioms Http3Spec.Properties.DoNothing.must_reject_uppercase
#print axioms Http3Spec.Properties.DoNothing.must_reject_data_first
#print axioms Http3Spec.Properties.DoNothing.must_reject_missing_settings
#print axioms Http3Spec.Properties.DoNothing.must_reject_control_closed
#print axioms Http3Spec.Properties.Wire.frame_iff
#print axioms Http3Spec.Properties.Wire.frame_roundtrip
#print axioms Http3Spec.Properties.Wire.encodesFrame_unique
#print axioms Http3Spec.Properties.Wire.sendable_no_error
#print axioms Http3Spec.Properties.Wire.uniHeader_type
#print axioms Http3Spec.Properties.Progress.receiver_never_stuck
#print axioms Http3Spec.Properties.Progress.startup_possible
#print axioms Http3Spec.Properties.Progress.startup_completes
#print axioms Http3Spec.Properties.Message.request_finishes
#print axioms Http3Spec.Properties.Message.response_finishes
#print axioms Http3Spec.Properties.Message.premises_hold
#print axioms Http3Spec.Properties.Message.message_never_stuck
#print axioms Http3Spec.Properties.Message.can_finish
#print axioms Http3Spec.Properties.Message.request_receives
#print axioms Http3Spec.Properties.Message.response_receives
#print axioms Http3Spec.Properties.Message.get_valid

end
