import EngineHttp1Acceptance.Timeouts
import RestsOnFoundations
import Http1Engine.Top.Timeouts

#rests_on_foundations
  Http1EngineRuns.http1_timeout_bounds
  Http1EngineRuns.http1_timeout_history
  Http1EngineRuns.http1_timeouts
  Http1ClockExample.native_wakes
  Http1ClockExample.missing_idle_refuted
  Http1ClockExample.missed_step_refuted
  Http1ClockExample.forgotten_wait_refuted
  Http1ClockExample.ignored_receipt_refuted
