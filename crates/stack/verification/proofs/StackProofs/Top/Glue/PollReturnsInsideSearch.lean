import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Glue.FirstOwedInside

/-! # The search for a message owed to the host itself returns -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerTop
open FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {c₀ : Config} {h : Hosted} {s : stackOn! lm im} {st : IpEvolvedState}

/-- Whether a packet turns back inside the host is always answered. -/
theorem turns_back_returns (at_ : RoutedAt (ipMem im) c₀ h s.ip st) (address : fictionet_core.addresses.Address) :
    ∃ home, tx.Stack.turns_back lm.mem im.mem s address = ok home := by
  obtain ⟨_, taken, -⟩ := at_.takes_itself address
  unfold tx.Stack.turns_back fictionet_layer_ip.Ip.loopback
  simp only [StackEffect.is_ip_medium_eq, taken, bind_ok, ← apply_ite ok]
  exact ⟨_, rfl⟩

/-- **`Stack::first_owed_inside` returns**, a place in the queue or its end. -/
theorem first_owed_inside_returns (at_ : RoutedAt (ipMem im) c₀ h s.ip st) :
    ∃ place, tx.Stack.first_owed_inside lm.mem im.mem s = ok place ∧ place ≤ s.ip.host.icmp.len := by
  have each (i : Usize) (inside : i < s.ip.host.icmp.len) : ∃ yes, tx.Stack.owed_inside lm.mem im.mem s i = ok yes := by
    obtain ⟨_, _, message⟩ := message_at at_.inv.owed (i := i.val) (by scalar_tac)
    obtain ⟨_, read, same, -⟩ := message.bytes_run at_.inv.icmpCountHalf
    obtain ⟨to_, found, -⟩ := packet_destination same message.version
    obtain ⟨home, turned⟩ := turns_back_returns at_ to_
    simp only [tx.Stack.owed_inside, message.begun_run at_.inv.icmpCountHalf, read, found, turned, bind_ok, ← apply_ite ok]
    exact ⟨_, rfl⟩
  suffices search : ∀ left (i : Usize), s.ip.host.icmp.len.val - i.val = left → i ≤ s.ip.host.icmp.len →
      ∃ place, tx.Stack.first_owed_inside_loop lm.mem im.mem s i = ok place ∧ place ≤ s.ip.host.icmp.len from search _ 0#usize rfl
          (by scalar_tac)
  intro left
  induction left with
  | zero => exact fun i none_ most => ⟨i, by rw [tx.Stack.first_owed_inside_loop, ite_eq_right (by scalar_tac)], most⟩
  | succ left ih =>
    intro i more most
    have inside : i < s.ip.host.icmp.len := by scalar_tac
    obtain ⟨yes, asked⟩ := each i inside
    rw [tx.Stack.first_owed_inside_loop, ite_eq_left inside, asked, bind_ok]
    cases yes with
    | true => exact ⟨i, rfl, most⟩
    | false =>
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok]
      exact ih next (by simp at value; omega) (by scalar_tac)

end StackGlue.Poll
