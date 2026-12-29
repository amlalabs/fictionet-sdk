import RfcFormLinkCalls.Memory
import LinkWork.AddressSixCalls
import LinkWork.QueueUp

/-! # Work of installing a configured IPv6 address -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

private noncomputable def installTail : Nat :=
  nd.Nd.draw.cost + discovery.active_at.cost + Link.schedule.cost +
    discovery.Link.new_own.cost + 1 + 6

/-- The work of installing an address with at most `N` frames owed and `P` places in the Neighbor Cache. -/
noncomputable def discovery.Link.configured_install_cost (N P : Nat) : Nat :=
  1 + (Link.ipv6_disabled.cost + (nd.is_multicast.cost + (8 + (1 +
    ((2 + N * (9 + 3 * N)) + ((1 + (8 + (12 + (1 + discovery.Link.configured_due_cost P)))) +
      (nd.Nd.own_capacity.cost + installTail)))))))

theorem discovery.Link.install_configured_work (self : lm.State) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.install lm.mem self now address anycast)
      (discovery.Link.configured_install_cost N self.nd.cache.val.length) := by
  unfold discovery.Link.configured_install_cost discovery.Link.install
  apply Bounded.bind_tick
  apply Bounded.bind (Link.ipv6_disabled.bounded lm.mem self)
  intro disabled
  apply Bounded.bind (nd.is_multicast.bounded address)
  intro group
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind (nd.Nd.own_place_configured_work self.nd address)
    intro prev
    apply Bounded.bind (K₁ := 1)
    · bound_ite
      · change Bounded _ (1 + 0)
        apply Bounded.bind_storage
        intro rows _
        bound_done_split
      · exact Bounded.pure_le _ _
    intro keep
    apply Bounded.bind_dep (Bounded.ite_same (fun _ => Bounded.pure_le self _)
      (fun _ => discovery.Link.drop_owed_na_configured_work self address N held))
    intro next c run
    have places : next.nd.cache.val.length = self.nd.cache.val.length := by
      split at run
      · rw [(Counted.run_pure_value_ok run).1]
      · exact discovery.Link.drop_owed_na_places run
    rw [← places]
    apply Bounded.bind (discovery.Link.withdraw_own_configured_work next address)
    intro updated
    apply Bounded.bind (nd.Nd.own_capacity.bounded lm.mem updated.nd)
    intro capacity
    have owe := Link.owe_up_configured_work (lm := lm)
    unfold installTail
    bound_done_split

theorem discovery.Link.request_install_configured_work (self : lm.State) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.request lm.mem self now (.Install address anycast none none))
      (1 + discovery.Link.configured_install_cost N self.nd.cache.val.length) := by
  unfold discovery.Link.request
  apply Bounded.bind_tick
  exact discovery.Link.install_configured_work self now address anycast N held

/-- The work of withdrawing an address with at most `N` frames owed and `P` places in the Neighbor Cache. -/
noncomputable def discovery.Link.configured_withdraw_cost (N P : Nat) : Nat :=
  1 + ((2 + N * (9 + 3 * N)) + (1 + (8 + (12 + (1 + discovery.Link.configured_due_cost P)))))

theorem discovery.Link.request_configured_work (self : lm.State) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) (N : Nat)
    (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.request lm.mem self now request)
      (1 + max (discovery.Link.configured_install_cost N self.nd.cache.val.length)
        (discovery.Link.configured_withdraw_cost N self.nd.cache.val.length)) := by
  unfold discovery.Link.request
  apply Bounded.bind_tick
  cases request with
  | Install address anycast preferred valid =>
    dsimp only
    bound_ite
    · exact Bounded.pure_le _ _
    · exact (discovery.Link.install_configured_work self now address anycast N held).mono
        (Nat.le_max_left _ _)
  | Withdraw address =>
    exact (discovery.Link.withdraw_configured_work self address N held).mono (Nat.le_max_right _ _)

end fictionet_layer_link.Counted
