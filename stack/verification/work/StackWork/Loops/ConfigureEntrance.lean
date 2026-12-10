import StackWork.Loops.ConfiguredWithdraw
import StackWork.Loops.ConfiguredFourWork
import StackWork.Loops.ConfigureSixEntrance
import StackWork.Loops.RouteWork
import StackProofs.Effect.AddressCount

/-! # Work composition of stack address and route configuration -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

private def deadlineWork : Nat :=
  1 + (fictionet_layer_link.Counted.Link.neighbours_len.cost +
    8 * (2 + fictionet_layer_link.Counted.spaced_from.cost +
      fictionet_layer_link.Counted.Link.ready_at.cost))

private def ipv4RoundWork : Nat :=
  1 + 43 + fictionet_layer_ip.Counted.mask4.cost + (8 + deadlineWork)

private theorem address_count_le (input output : Usize) (cost : Nat)
    (run : (address_count input).run = ok (output, cost)) : output.val ≤ 8 := by
  have native := (address_count.erase input output).mpr ⟨cost, run⟩
  rw [StackEffect.address_count_val native]
  omega

theorem Stack.configure_work (self : Stack)
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) (routing : Routing)
    (V B R Q I C D : Nat)
    (validCost : ∀ a b, Bounded (fictionet_layer_ip.Counted.Ip.addrs_valid ipMem a b) V)
    (broadcastCost : ∀ link rows, Bounded
      (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Mem link rows) B)
    (requestCost : ∀ (link : ArrayLink) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link self.last_now
        (.Install address false none none)) R)
    (withdrawCost : ∀ link limit, limit.val ≤ 8 →
      Bounded (Stack.configure_loop3 addrs6 self.last_now limit link 0#usize) Q)
    (configuredCost : ∀ ip, Bounded (fictionet_layer_ip.Counted.Ip.configured ipMem ip) I)
    (configureSixCost : ∀ s, s.addrs6_len.val ≤ 8 → Bounded (Stack.configure6 s) C)
    (drainCost : ∀ s, Bounded (Stack.drain_link_up s) D) :
    Bounded (Stack.configure self addrs4 len4 addrs6 len6 routing)
      (1 + (address_count.cost + (address_count.cost + V +
        self.link.addresses_len.val * (1 + (13 + deadlineWork)) +
        8 * ipv4RoundWork + B + 8 * (1 + R) + Q + 51 + I + C + D +
        Stack.sync_link_due.cost))) := by
  unfold Stack.configure
  apply Bounded.bind_tick
  apply Bounded.bind_dep (address_count.bounded len4)
  intro count4 c4 read4
  have h4 := address_count_le len4 count4 c4 read4
  have costEq : address_count.cost + V +
        self.link.addresses_len.val * (1 + (13 + deadlineWork)) +
        8 * ipv4RoundWork + B + 8 * (1 + R) + Q + 51 + I + C + D +
        Stack.sync_link_due.cost =
      address_count.cost + (V + self.link.addresses_len.val * (1 + (13 + deadlineWork)) +
        8 * ipv4RoundWork + B + 8 * (1 + R) + Q + 51 + I + C + D +
        Stack.sync_link_due.cost) := by omega
  rw [costEq]
  apply Bounded.bind_dep (address_count.bounded len6)
  intro count6 c6 read6
  have h6 := address_count_le len6 count6 c6 read6
  have first := Stack.configure_ipv4_withdraw_work self.link
  change Bounded _ (self.link.addresses_len.val * (1 + (13 + deadlineWork))) at first
  have second : ∀ host link broadcasts count, Bounded
      (Stack.configure_loop1 addrs4 count4 host link broadcasts count 0#usize)
        (8 * ipv4RoundWork) := by
    intro host link broadcasts count
    apply (Stack.configure_loop1_fixed_work addrs4 count4 host link broadcasts count 0#usize).mono
    change (count4.val - (0#usize).val) * ipv4RoundWork ≤ 8 * ipv4RoundWork
    exact Nat.mul_le_mul_right _ (by omega)
  have third : ∀ link, Bounded (Stack.configure_loop2 addrs6 self.last_now count6 link 0#usize)
      (8 * (1 + R)) := by
    intro link
    apply (Stack.configure_loop2_work addrs6 self.last_now count6 link 0#usize R requestCost).mono
    exact Nat.mul_le_mul_right _ (by omega)
  have fourth := fun link => withdrawCost link count6 h6
  have routes := fun host => install_routes_work host routing
  have six := configureSixCost
  bound_done_split

end fictionet_stack.Counted
