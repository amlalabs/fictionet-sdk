import NetProofs.Lemmas.Configured.SettlesQuiet
import StackProofs.Effect.Stack.DrainLinkUp
import StackProofs.Effect.Ingress.DeliverLinkUpNotice

/-! # Draining address reports leaves IP as it is

`Stack::drain_link_up` pulls the link's notices and hands each to IP. On a
link whose notices are all address reports, with no timer due, every pull
hands up the next report, which IP takes with no change
(`deliver_link_up_notice_address`), and the last pull finds nothing; so
the drain leaves IP as it was (`drain_addresses`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- The drain of a link that owes IP only address reports, before its
timers are due, leaves IP as it is. -/
theorem drain_addresses {R MB : Usize} (now : U64) :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackDifftest.StackIp R MB) (failed : Bool) res,
      l.owed_up_len.val = n → l.owed_up_start.val < 32 → l.now.val < l.due.val →
      now.val < l.due.val → max now.val l.now.val < l.arp_due.val → UpAddresses l →
      Stack.drain_link_up_loop l ip failed now false = ok res → res.2.1 = ip := by
  intro n
  induction n with
  | zero =>
    intro l ip failed res len _ _ due _ _ run
    rw [StackDifftest.drain_link_up_empty_before_due l ip failed now
      (UScalar.eq_of_val_eq (by rw [len]; rfl)) due] at run
    cases Library.ok_inj run
    rfl
  | succ n ih =>
    intro l ip failed res len start clock due arp up run
    obtain ⟨item, l2, -, pull, -, start2, len2, clock2, arp2, -, -, -, due2, arpSame, -, ring⟩ :=
      StackDifftest.pull_owed_up_before_due_with_order l now n len start clock due arp
    unfold UpAddresses at up
    rw [len, ring] at up
    obtain ⟨r, rfl⟩ := up item List.mem_cons_self
    rw [StackDifftest.drain_link_up_loop_step_up_to l l2 ip ip failed false now _ pull rfl
      (StackDifftest.deliver_link_up_notice_address ip now r)] at run
    refine ih l2 ip _ res len2 start2 clock2 (by rw [due2]; exact due) ?_ ?_ run
    · rw [arpSame] at arp2 ⊢
      exact Nat.max_lt.mpr ⟨(Nat.max_lt.mp arp).1, arp2⟩
    · unfold UpAddresses
      rw [len2]
      exact fun x hx => up x (List.mem_cons_of_mem _ hx)

end NetConfigured
