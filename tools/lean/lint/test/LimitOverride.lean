/-! Raised resource limits in hand-written Lean: this file must fail to build. -/

set_option maxHeartbeats 400000 in
theorem one : True := trivial
-- error: fragile proof (limit): maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

set_option synthInstance.maxHeartbeats 40000
-- error: fragile proof (limit): synthInstance.maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

set_option synthInstance.maxSize 256
-- error: fragile proof (limit): synthInstance.maxSize in hand-written Lean; make the proof smaller instead of raising the limit

theorem two : True := by
  set_option maxRecDepth 4096 in
  trivial
-- error: fragile proof (limit): maxRecDepth in hand-written Lean; make the proof smaller instead of raising the limit

unlock_limits
-- error: fragile proof (limit): unlock_limits in hand-written Lean; make the proof smaller instead of raising the limit
