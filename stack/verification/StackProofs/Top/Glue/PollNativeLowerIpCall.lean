import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Driven.Rel
import StackProofs.Effect.Tx.Memory

/-! Which native call a lower preparation makes on IP.

With something to drain the stack asks IP to prepare. With nothing it moves the path MTU clock
by itself (`stack/src/tx.rs`, `prepare_lower`). With a frame of Link's own it asks IP nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

inductive NativeLowerIpCall (s mid : Stack R MB) : Option tx.LowerStep → Prop
  | pathMtuClock {host : _}
      (run : fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now = ok host)
      (ip : mid.ip = { s.ip with host := host }) : NativeLowerIpCall s mid none
  | prepare {plan : Option tx.LowerStep} {answer : _} {ip : StackEffect.StackIp R MB}
      (run : (StackDriven.ipTakes R MB).LayerInst.prepare s.ip s.last_now = ok (answer, ip)) :
      NativeLowerIpCall s mid plan
  | link {plan : tx.LinkPlan} (ip : mid.ip = s.ip) : NativeLowerIpCall s mid (some (.Link plan))

private theorem ip_prepares {s mid : Stack R MB} {plan : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower_ip s = ok (plan, mid)) :
    ∃ answer ip, (StackDriven.ipTakes R MB).LayerInst.prepare s.ip s.last_now = ok (answer, ip) := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨_, asked, _⟩ := Library.bind_ok_inv run
  unfold tx.Stack.prepare_ip at asked
  obtain ⟨⟨answer, ip⟩, prepared, _⟩ := Library.bind_ok_inv asked
  exact ⟨answer, ip, prepared⟩

theorem native_lower_ip_call {s mid : Stack R MB} {plan : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower s = ok (plan, mid)) : NativeLowerIpCall s mid plan := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
    replace run : tx.Stack.prepare_lower_link s = ok (plan, mid) := run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨own, linked⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨clock, ip, _⟩ := prepare_link_spec link
    cases own with
    | some _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .link ip
    | none =>
      obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true =>
        obtain ⟨_, _, prepared⟩ := ip_prepares (s := linked) run
        rw [ip, clock] at prepared
        exact .prepare prepared
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [ip, clock] at moved
        exact .pathMtuClock moved (by rw [ip])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
    cases drainIp with
    | true =>
      obtain ⟨_, _, prepared⟩ := ip_prepares run
      exact .prepare prepared
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .pathMtuClock moved rfl

#print axioms native_lower_ip_call

end StackGlue.Poll
