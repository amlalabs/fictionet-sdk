import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedModel

/-! # The stored reassembly timeout reads back as a duration

Only the setter adds a change, and every call of IP keeps the setting (`IpTimedRun.setting`). So the
stored milliseconds are the constructor's or those of some setter call, and the public setter's come
from a duration. The stack's own setter takes any milliseconds; there the bound is the caller's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `ms` milliseconds fit the microseconds of a duration. -/
def TimeoutFits (ms : U64) : Prop := ms.val * 1000 ≤ U64.max

theorem timeoutFits_constructor : TimeoutFits 60000#u64 := by
  unfold TimeoutFits; scalar_tac

theorem timeoutFits_of_duration {timeout : time.Duration} {ms : U64}
    (value : ms.val = timeout.micros.val / 1000) : TimeoutFits ms := by
  unfold TimeoutFits
  have : timeout.micros.val ≤ U64.max := by scalar_tac
  omega

/-- The setting in force is one of those made. -/
theorem ReassemblyTimeoutReached.stored_fits {changes : List ReassemblyTimeoutChange}
    {ip : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes ip)
    (fits : ∀ change ∈ changes, TimeoutFits change.ms) :
    TimeoutFits ip.host.config.reassembly_timeout_ms := by
  obtain ⟨_, last, rfl, current, _⟩ := reached.current
  rw [current]
  exact fits last (by simp)

/-- The public observer returns at every reached state, with the stored milliseconds. -/
theorem ReassemblyTimeoutReached.read_returns {changes : List ReassemblyTimeoutChange}
    {i : iface.InterfaceOf R MB} (reached : ReassemblyTimeoutReached changes i.stack.ip)
    (fits : ∀ change ∈ changes, TimeoutFits change.ms) :
    ∃ read : time.Duration,
      read.micros.val = i.stack.ip.host.config.reassembly_timeout_ms.val * 1000 ∧
      (do let stack ← iface.InterfaceOf.impl.stack i
          let ms ← Stack.reassembly_timeout_ms stack
          time.Duration.from_millis ms) = ok read := by
  have bound := reached.stored_fits fits
  obtain ⟨micros, product, value⟩ := Library.ok_of_spec
    (U64.mul_spec (x := i.stack.ip.host.config.reassembly_timeout_ms) (y := 1000#u64)
      (by unfold TimeoutFits at bound; scalar_tac))
  refine ⟨{ micros }, by simpa using value, ?_⟩
  simp only [iface.InterfaceOf.impl.stack, Stack.reassembly_timeout_ms, Std.bind_ok,
    time.Duration.from_millis, product]

end StackGlue.Poll
