import LinkWork.AddressWithdraw
import LinkWork.ReportQuery
import LinkWork.AddressSixInstall
import LinkWork.Loops.RouterQuery

/-! # Work composition for the link control entrance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private noncomputable def ipv4Work (N : Nat) : Nat := Link.withdraw4Work N

theorem Link.address4_configured_work (self : ArrayLink)
    (request : fictionet_interface_packets.Address4Request) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (Link.address4 Mem self request) (ipv4Work N) := by
  cases request with
  | Install address =>
    apply (Link.install4_configured_work self address).mono
    unfold ipv4Work Link.withdraw4Work
    omega
  | Withdraw address => exact Link.withdraw4_configured_work self address N held

private theorem advance_owed_len (self : ArrayLink) (now : U64) (next : ArrayLink)
    (c : Nat) (run : (Link.advance Mem self now).run = ok (next, c)) :
    next.owed_len = self.owed_len := by
  have native := (Link.advance.erase Mem self now next).mpr ⟨c, run⟩
  unfold fictionet_layer_link.Link.advance at native
  obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  split at native
  · have e := Library.ok_inj native
    subst next
    rfl
  · have e := Library.ok_inj native
    subst next
    rfl

theorem Link.call_configured_work (self : ArrayLink) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N A C : Nat) (held : self.owed_len.val ≤ N)
    (requestCost : ∀ self now request, Bounded (discovery.Link.request Mem self now request) A)
    (confirmCost : ∀ self now confirm, Bounded (discovery.Link.confirm6 Mem self now confirm) C) :
    Bounded (Link.call Mem self now call)
      (1 + (Link.advance.cost + (ipv4Work N + A + C + 49))) := by
  unfold Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.advance.bounded Mem self now)
  intro next c run
  have ipv4 := fun request => Link.address4_configured_work next request N
    (by rw [advance_owed_len self now next c run]; exact held)
  have report := address_report_work next
  have parameters := discovery.Link.parameters_configured_work next
  cases call <;> bound_done_split

theorem discovery.Link.confirm6_configured_work (self : ArrayLink) (now : U64)
    (confirm : fictionet_interface_packets.Confirm) (A : Nat)
    (applyCost : ∀ self address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.Yes) A) :
    Bounded (discovery.Link.confirm6 Mem self now confirm)
      (1 + (Link.ipv6_disabled.cost + (12 + nd.nud_step.cost + A))) := by
  unfold discovery.Link.confirm6
  apply Bounded.bind_tick
  apply Bounded.bind (K₂ := 12 + nd.nud_step.cost + A) (Link.ipv6_disabled.bounded Mem self)
  intro disabled
  bound_ite
  · exact Bounded.pure_le _ _
  · have entry := nd.Nd.entry_configured_work self.nd confirm.neighbor
    bound_done_split

theorem Link.call_fixed_work (self : ArrayLink) (now : U64)
    (call : fictionet_interface_packets.LinkCall) (N A : Nat)
    (held : self.owed_len.val ≤ N)
    (applyCost : ∀ self now address after actions, Bounded
      (discovery.Link.apply6 Mem self now address after actions discovery.Confirmed.Yes) A) :
    Bounded (Link.call Mem self now call)
      (1 + (Link.advance.cost + (ipv4Work N +
        (1 + max (discovery.Link.configured_install_cost N) (discovery.Link.configured_withdraw_cost N)) +
        (1 + (Link.ipv6_disabled.cost + (12 + nd.nud_step.cost + A))) +
        49))) := by
  unfold Link.call
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Link.advance.bounded Mem self now)
  intro next c run
  have len := advance_owed_len self now next c run
  have nextHeld : next.owed_len.val ≤ N := by rw [len]; exact held
  have request := fun r => discovery.Link.request_configured_work next next.now r N nextHeld
  have confirm := fun cf => discovery.Link.confirm6_configured_work next next.now cf A
    (fun self address after actions => applyCost self next.now address after actions)
  have ipv4 := fun request => Link.address4_configured_work next request N nextHeld
  have report := address_report_work next
  have parameters := discovery.Link.parameters_configured_work next
  cases call <;> bound_done_split

end fictionet_layer_link.Counted
