import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollLinkDeviceFramesLower
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPoll
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit

/-! # The calls of one step below the transports, at a state public calls reach -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {i : p.Iface} {m : PublicModel p}

/-- A time a program can give is in the lower half of the clock. -/
theorem stack_time_half {t : U64} (early : t ≤ facade.MAX_INSTANT_MS) : t.val < U64.max / 2 := by
  have early := stack_time_low early
  have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rw [fictionet_layer_tcp.seq.FAR_val] at early
  omega

theorem PublicLowerReached.unlimited_ready (reached : PublicLowerReached p i m) : LowerStackReady (unlimitedStack i.stack) :=
  ⟨reached.ready.linkDue, reached.ready.linkClock, reached.ready.ipClock⟩

theorem lower_step_crossed {stack : stackOn! p.link p.R p.MB} {now : time.Instant} {dev dev' : p.D} {went : iface.Went}
    (reached : PublicLowerReached p i m)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.driver i.stack now dev = ok (went, stack, dev')) :
    ∃ link ip frames, ColdWildcardLowerCrossed p.driver now (unlimitedStack i.stack) (unlimitedStack stack) dev dev' went
      link ip frames := by
  obtain ⟨_, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  obtain ⟨_, _, _, _, _, _, crossed, -⟩ :=
    coldWildcardStaged_lower_step_device_transmit staged reached.unlimited_ready (lower_step_unlimited run).1
  exact ⟨_, _, _, crossed⟩

end StackGlue.Poll
