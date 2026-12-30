import EngineHttp1Acceptance.Timeouts
import EngineHttp1Acceptance.FirstInput
import RestsOnFoundations
import Http1Engine.Top.Timeouts
import Http1Engine.Top.Returns

#rests_on_foundations
  Http1EngineRuns.http1_timeout_bounds
  Http1EngineRuns.http1_timeout_history
  Http1EngineRuns.http1_timeouts
  Http1ClockExample.native_wakes
  Http1ClockExample.missing_idle_refuted
  Http1ClockExample.missed_step_refuted
  Http1ClockExample.forgotten_wait_refuted
  Http1ClockExample.ignored_receipt_refuted

#rests_on_foundations
  Http1EngineReturns.new_returns
  Http1EngineReturns.live_returns
  Http1EngineReturns.overrun_returns
  Http1EngineReturns.request_returns
  Http1EngineReturns.response_returns
  Http1EngineReturns.fields_returns
  Http1EngineReturns.field_returns
  Http1EngineReturns.octets_returns
  Http1EngineReturns.admits_returns
  Http1EngineReturns.holds_up_returns
  Http1EngineReturns.holds_down_returns
  Http1EngineReturns.room_below_returns
  Http1EngineReturns.room_above_returns
  Http1EngineReturns.wake_returns
  Http1EngineReturns.rest_returns
  Http1EngineReturns.give_above_returns
  Http1EngineReturns.give_below_returns
  Http1EngineReturns.take_above_returns
  Http1EngineReturns.step_returns_unless_working
  Http1EngineReturns.take_below_refused
  Http1EngineReturns.take_below_failure_returns
  Http1EngineReturns.take_below_returns_unless_working
  Http1EngineReturns.public_returns_iff
  Http1EngineReturns.step_returns
  Http1EngineReturns.take_below_returns
  Http1EngineReturns.public_returns
  Http1InputExample.largest_input
  Http1InputExample.decoder_required
