import StackProofs.Acceptance.OnMemory
import FictionetStack
import Library
import RfcFormIpReading
import ClockEndProofs

/-! The stack hands the given duration to its IP host in whole milliseconds, a part of one as a whole one, as the IPv4
reassembly timeout. The host takes the timeouts `RfcFormIpReading.reassemblyTimeoutOk` takes
(from one millisecond up to half the largest `u64`) and answers true; it refuses any other,
answers false, and the stack stays as it was. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- The stack with the IPv4 reassembly timeout `ms` stored in its IP host. -/
def withReassemblyTimeout (stack : stackOn! lm im) (ms : U64) : stackOn! lm im :=
  { stack with ip := { stack.ip with host := { stack.ip.host with
      config := { stack.ip.host.config with reassembly_timeout_ms := ms } } } }

/-- A span in whole milliseconds, a part of one as a whole one, as the stack counts it. -/
def millis (timeout : core.time.Duration) : U64 :=
  ⟨BitVec.ofNat 64 ((min (ClockEnd.micros timeout) U64.max + 999) / 1000)⟩

theorem millis_val (timeout : core.time.Duration) :
    (millis timeout).val = (min (ClockEnd.micros timeout) U64.max + 999) / 1000 :=
  Nat.mod_eq_of_lt (by scalar_tac)

theorem millis_run (timeout : core.time.Duration) :
    ∃ n, fictionet_core.Time.micros_of timeout = ok n ∧ core.num.U64.div_ceil n 1000#u64 = ok (millis timeout) := by
  obtain ⟨n, run, value⟩ := ClockEnd.micros_of_spec timeout
  obtain ⟨ms, up, whole⟩ := Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds n 1000#u64 (by simp))
  refine ⟨n, run, up.trans (congrArg ok (UScalar.eq_of_val_eq ?_))⟩
  rw [millis_val]
  scalar_tac

private theorem set_reassembly_timeout_bounds (stack : stackOn! lm im) (timeout : core.time.Duration) :
    Stack.set_reassembly_timeout lm.mem im.mem stack timeout =
      if (millis timeout).val = 0 ∨ U64.max / 2 < (millis timeout).val then ok (false, stack)
      else ok (true, withReassemblyTimeout stack (millis timeout)) := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨h, call, hv⟩ := Library.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have value : h.val = U64.max / 2 := by rw [hv, hmax64]; rfl
  unfold Stack.set_reassembly_timeout fictionet_layer_ip.Ip.set_reassembly_timeout_ms
    fictionet_layer_ip.reassembly_timeout_valid withReassemblyTimeout
  obtain ⟨n, counted, up⟩ := millis_run timeout
  simp only [counted, up, call, bind_ok]
  generalize millis timeout = ms
  by_cases zero : ms.val = 0
  · have : ms = 0#u64 := UScalar.eq_of_val_eq zero
    simp [this]
  · by_cases above : U64.max / 2 < ms.val
    · have notLe : ¬ ms ≤ h := by scalar_tac
      simp [notLe, zero, above]
    · have notZero : ms ≠ 0#u64 := fun e => zero (by rw [e]; rfl)
      have le : ms ≤ h := by scalar_tac
      simp [notZero, le, zero, above]

/-- The answer is whether `reassemblyTimeoutOk` takes the duration's whole milliseconds; only a
timeout it takes is stored. -/
theorem set_reassembly_timeout_eq (stack : stackOn! lm im) (timeout : core.time.Duration) :
    Stack.set_reassembly_timeout lm.mem im.mem stack timeout =
      ok (RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val,
        if RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val then
          withReassemblyTimeout stack (millis timeout) else stack) := by
  rw [set_reassembly_timeout_bounds]
  by_cases out : (millis timeout).val = 0 ∨ U64.max / 2 < (millis timeout).val
  · have refused : RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val = false := by
      simp only [RfcFormIpReading.reassemblyTimeoutOk, decide_eq_false_iff_not]; omega
    rw [ite_eq_left out, refused]; rfl
  · have taken : RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val = true := by
      simp only [RfcFormIpReading.reassemblyTimeoutOk, decide_eq_true_eq]; omega
    rw [ite_eq_right out, taken]; rfl

/-- The call returns, at any state and for any duration. -/
theorem set_reassembly_timeout_returns (stack : stackOn! lm im) (timeout : core.time.Duration) :
    ∃ answer next, Stack.set_reassembly_timeout lm.mem im.mem stack timeout = ok (answer, next) :=
  ⟨_, _, set_reassembly_timeout_eq stack timeout⟩

/-- The getter answers the stored milliseconds as a duration. -/
theorem reassembly_timeout_eq (stack : stackOn! lm im) :
    ∃ read : core.time.Duration, Stack.reassembly_timeout lm.mem im.mem stack = ok read ∧
      read.secs.val * 1000000000 + read.nanos.val = stack.ip.host.config.reassembly_timeout_ms.val * 1000000 := by
  obtain ⟨read, run, -, value⟩ := ClockEnd.duration_from_millis_spec stack.ip.host.config.reassembly_timeout_ms
  exact ⟨read, by simp only [Stack.reassembly_timeout, fictionet_layer_ip.Ip.reassembly_timeout_ms, bind_ok, run], value⟩

/-- What the call did: whole milliseconds `reassemblyTimeoutOk` takes are stored and answered
true; any other are refused, answered false, and the stack is the same. -/
theorem set_reassembly_timeout_cases {stack next : stackOn! lm im} {timeout : core.time.Duration}
    {answer : Bool} (ran : Stack.set_reassembly_timeout lm.mem im.mem stack timeout = ok (answer, next)) :
    (answer = true ∧ RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val = true ∧
        next = withReassemblyTimeout stack (millis timeout)) ∨
      (answer = false ∧ RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val = false ∧
        next = stack) := by
  rw [set_reassembly_timeout_eq] at ran
  simp only [ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  cases RfcFormIpReading.reassemblyTimeoutOk (millis timeout).val
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩

end StackEffect
