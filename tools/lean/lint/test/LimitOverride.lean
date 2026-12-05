/-! Raised resource limits and skipped checks in hand-written Lean: this
file must fail to build, with one error for each. -/

set_option maxHeartbeats 400000 in
theorem one : True := trivial
-- error: raised limit: maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

set_option synthInstance.maxHeartbeats 40000
-- error: raised limit: synthInstance.maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

set_option synthInstance.maxSize 256
-- error: raised limit: synthInstance.maxSize in hand-written Lean; make the proof smaller instead of raising the limit

theorem two : True := by
  set_option maxRecDepth 4096 in
  trivial
-- error: raised limit: maxRecDepth in hand-written Lean; make the proof smaller instead of raising the limit

theorem three : True := by set_option maxHeartbeats 0 in trivial
-- error: raised limit: maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

set_option maxSynthPendingDepth 5 in
theorem four : True := trivial
-- error: raised limit: maxSynthPendingDepth in hand-written Lean; make the proof smaller instead of raising the limit

set_option debug.skipKernelTC true in
theorem five : True := trivial
-- error: raised limit: debug.skipKernelTC in hand-written Lean; make the proof smaller instead of raising the limit

theorem six : 1 + 1 = 2 := by simp (config := { maxSteps := 10000000 })
-- error: raised limit: maxSteps in hand-written Lean; make the proof smaller instead of raising the limit

theorem seven : 1 + 1 = 2 := by simp (maxSteps := 10000000)
-- error: raised limit: maxSteps in hand-written Lean; make the proof smaller instead of raising the limit

theorem eight : True := (set_option maxRecDepth 4096 in trivial)
-- error: raised limit: maxRecDepth in hand-written Lean; make the proof smaller instead of raising the limit

unlock_limits
-- error: raised limit: unlock_limits in hand-written Lean; make the proof smaller instead of raising the limit

set_option fragile.enabled false in
theorem nine : True := trivial
-- error: raised limit: fragile.enabled in hand-written Lean; make the proof smaller instead of raising the limit

set_option fragile.strict false
-- error: raised limit: fragile.strict in hand-written Lean; make the proof smaller instead of raising the limit
