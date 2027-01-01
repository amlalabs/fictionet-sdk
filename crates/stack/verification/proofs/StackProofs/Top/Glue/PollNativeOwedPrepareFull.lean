import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeOwedPrepareQueue
import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import FictionetStack.Groups.tx_LowerStep_frame_len
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_send
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! A denied lower device loan returns the actual prepared IP queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- The request and writeback of a device loan with insufficient capacity. -/
inductive NativeLowerLoanUnavailable (driver : device.Device D) (now : fictionet_core.Time)
    (dev : D) (len : Usize) : D → Prop
  | denied {back : Option (Slice U8) → D}
      (asked : driver.transmit dev now len = ok (none, back)) :
      NativeLowerLoanUnavailable driver now dev len (back none)
  | short {loan : Slice U8} {back : Option (Slice U8) → D}
      (asked : driver.transmit dev now len = ok (some loan, back))
      (short : loan.len < len) :
      NativeLowerLoanUnavailable driver now dev len (back (some loan))

/-- A native lower call that returned Full has executed precisely the
unavailable loan with the planned length. No writer ran after preparation. -/
theorem native_lower_full_of_plan
    {driver : device.Device D} {now : fictionet_core.Time} {dev dev' : D}
    {before staged after : stackOn! lm im} {plan : tx.LowerStep} {len : Usize}
    (prepare : tx.Stack.prepare_lower lm.mem im.mem before = ok (some plan, staged))
    (length : tx.LowerStep.frame_len plan = ok len)
    (ran : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (.Full, after, dev')) :
    after = staged ∧ NativeLowerLoanUnavailable driver now dev len dev' := by
  unfold iface.egress.InterfaceOf.lower_step at ran
  rw [prepare, bind_ok, uncurry_apply_pair] at ran
  change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver staged now dev plan = _ at ran
  unfold iface.egress.InterfaceOf.lower_send at ran
  rw [length, bind_ok] at ran
  obtain ⟨⟨effective, put⟩, lent, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases effective with
  | none =>
    cases Library.ok_inj ran
    unfold iface.egress.lent at lent
    obtain ⟨⟨raw, back⟩, asked, lent⟩ := Library.bind_ok_inv lent
    simp only [uncurry_apply_pair] at lent
    cases raw with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj lent
      exact ⟨rfl, .denied asked⟩
    | some loan =>
      dsimp only at lent
      by_cases enough : len ≤ loan.len
      · rw [ite_eq_left enough] at lent
        cases (Library.ok_pair_inj lent).1
      · rw [ite_eq_right enough] at lent
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj lent
        exact ⟨rfl, .short asked (lt_of_not_ge enough)⟩
  | some loan =>
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran

#print axioms native_lower_full_of_plan

end StackGlue.Poll
