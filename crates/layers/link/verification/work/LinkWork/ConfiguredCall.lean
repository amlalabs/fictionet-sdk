import RfcFormLinkCalls.Memory
import LinkWork.AddressWithdraw
import LinkWork.ReportQuery
import LinkWork.AddressSixInstall
import LinkWork.Loops.RouterQuery

/-! # Work composition for the link control entrance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem Link.address4_configured_work (self : lm.State)
    (request : fictionet_interface_packets.Address4Request) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (Link.address4 lm.mem self request) (Link.withdraw4Work N self.neighbours.val.length) := by
  cases request with
  | Install address =>
    apply (Link.install4_configured_work self address).mono
    unfold Link.withdraw4Work
    omega
  | Withdraw address => exact Link.withdraw4_configured_work self address N held

private theorem advance_keeps (self : lm.State) (now : U64) (next : lm.State)
    (c : Nat) (run : (Link.advance lm.mem self now).run = ok (next, c)) :
    next.owed_len = self.owed_len ∧ next.neighbours = self.neighbours ∧ next.nd = self.nd := by
  have native := (Link.advance.erase lm.mem self now next).mpr ⟨c, run⟩
  rw [LinkEffect.advance_eq] at native
  obtain rfl := Library.ok_inj native
  exact ⟨rfl, rfl, rfl⟩

theorem Link.call_configured_work (self : lm.State) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N A C : Nat) (held : self.owed_len.val ≤ N)
    (requestCost : ∀ self now request, Bounded (discovery.Link.request lm.mem self now request) A)
    (confirmCost : ∀ self now confirm, Bounded (discovery.Link.confirm6 lm.mem self now confirm) C) :
    Bounded (Link.call lm.mem self now call)
      (1 + (Link.advance.cost + (Link.withdraw4Work N self.neighbours.val.length + A + C +
        (33 + 2 * self.nd.cache.val.length)))) := by
  unfold Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.advance.bounded lm.mem self now)
  intro next c run
  obtain ⟨len, rows, tables⟩ := advance_keeps self now next c run
  rw [← rows, ← tables]
  have ipv4 := fun request => Link.address4_configured_work next request N (by rw [len]; exact held)
  have report := address_report_work next
  have parameters := discovery.Link.parameters_configured_work next
  cases call <;> bound_done_split

theorem discovery.Link.confirm6_configured_work (self : lm.State) (now : U64)
    (confirm : fictionet_interface_packets.Confirm) (A : Nat)
    (applyCost : ∀ address after actions, Bounded
      (discovery.Link.apply6 lm.mem self now address after actions discovery.Confirmed.Yes) A) :
    Bounded (discovery.Link.confirm6 lm.mem self now confirm)
      (1 + (Link.ipv6_disabled.cost + (4 + self.nd.cache.val.length + nd.nud_step.cost + A))) := by
  unfold discovery.Link.confirm6
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 4 + self.nd.cache.val.length + nd.nud_step.cost + A) (Link.ipv6_disabled.bounded lm.mem self)
  intro disabled
  bound_ite
  · exact Bounded.pure_le _ _
  · have entry := nd.Nd.entry_configured_work self.nd confirm.neighbor
    bound_done_split

theorem Link.call_fixed_work (self : lm.State) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N A : Nat)
    (held : self.owed_len.val ≤ N)
    (applyCost : ∀ (l : lm.State) now address after actions, l.nd = self.nd → Bounded
      (discovery.Link.apply6 lm.mem l now address after actions discovery.Confirmed.Yes) A) :
    Bounded (Link.call lm.mem self now call)
      (1 + (Link.advance.cost + (Link.withdraw4Work N self.neighbours.val.length +
        (1 + max (discovery.Link.configured_install_cost N self.nd.cache.val.length)
          (discovery.Link.configured_withdraw_cost N self.nd.cache.val.length)) +
        (1 + (Link.ipv6_disabled.cost + (4 + self.nd.cache.val.length + nd.nud_step.cost + A))) +
        (33 + 2 * self.nd.cache.val.length)))) := by
  unfold Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.advance.bounded lm.mem self now)
  intro next c run
  obtain ⟨len, rows, tables⟩ := advance_keeps self now next c run
  rw [← rows, ← tables]
  have nextHeld : next.owed_len.val ≤ N := by rw [len]; exact held
  have request := fun r => discovery.Link.request_configured_work next next.now r N nextHeld
  have confirm := fun cf => discovery.Link.confirm6_configured_work next next.now cf A
    (fun address after actions => applyCost next next.now address after actions tables)
  have ipv4 := fun request => Link.address4_configured_work next request N nextHeld
  have report := address_report_work next
  have parameters := discovery.Link.parameters_configured_work next
  cases call <;> bound_done_split

end fictionet_layer_link.Counted
