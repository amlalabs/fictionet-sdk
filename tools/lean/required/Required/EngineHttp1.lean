import EngineHttp1Acceptance.Refusals
import Http1Engine.Effect.Refusal.Run
import EngineHttp1Acceptance.Timeouts
import EngineHttp1Acceptance.FirstInput
import EngineHttp1Acceptance.Overrun
import RestsOnFoundations
import Http1Engine.Top.Timeouts
import Http1Engine.Effect.Overrun.Never
import Http1Engine.Effect.Timeout.Stop
import Http1Engine.Effect.Timeout.ErrorSpace
import Http1Engine.Effect.Timeout.ErrorOrder
import Http1Engine.Effect.Timeout.Origins
import Http1Engine.Effect.Timeout.Limit
import Http1Engine.Top.Returns

#rests_on_foundations
  Http1EngineRuns.http1_timeout_bounds
  Http1EngineRuns.http1_timeout_history
  Http1Timeout.http1_step_activity
  Http1Timeout.http1_step_wait
  Http1Timeout.http1_step_effects
  Http1EngineRuns.http1_timeout_space
  Http1Timeout.http1_clock_limit
  Http1Timeout.http1_command_wait
  Http1Timeout.http1_idle_origin
  Http1Timeout.http1_idle_stop
  Http1Timeout.http1_delivery_space
  Http1Timeout.http1_idle_without_pull
  Http1Timeout.http1_error_space
  Http1Timeout.http1_error_order
  Http1EngineRuns.http1_timeouts
  Http1ClockExample.native_wakes
  Http1ClockExample.working_restart_refuted
  Http1ClockExample.silent_release_refuted
  Http1ClockExample.missing_idle_refuted
  Http1ClockExample.missed_step_refuted
  Http1ClockExample.forgotten_wait_refuted
  Http1ClockExample.ignored_receipt_refuted
  Http1Timeout.http1_never_overruns
  Http1OverrunExample.late_refuted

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
  Http1EngineReturns.take_below_refused
  Http1EngineReturns.take_below_failure_returns
  Http1EngineReturns.step_returns
  Http1EngineReturns.take_below_returns
  Http1EngineReturns.public_returns
  Http1InputExample.largest_input
  Http1InputExample.decoder_required

#rests_on_foundations
  Http1Reports.rejected_heads
  Http1ReportExample.silent_refuted
  Http1ReportExample.wrong_status_refuted
