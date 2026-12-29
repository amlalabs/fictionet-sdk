import StackProofs.Acceptance.OnMemory
import LinkWork.AddressSixInstall

/-! # Work of installing an IPv6 address the link has no place for yet

`Stack.configure` reads the address's place first and installs only an
absent one, so the installation's own withdrawal ends after its place read. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_layer_link.Counted

/-- Installing an absent address, with an owed queue of at most `N`. -/
noncomputable def discovery.Link.absent_install_cost (N : Nat) : Nat :=
  1 + (Link.ipv6_disabled.cost + (nd.is_multicast.cost + (8 +
    ((2 + N * (9 + 3 * N)) + (9 + (nd.Nd.own_capacity.cost +
      (nd.Nd.draw.cost + discovery.active_at.cost + Link.schedule.cost +
        discovery.Link.new_own.cost + 1 + 6)))))))

/-- The place read of `configure` fits in what an absent address saves. -/
theorem discovery.Link.absent_install_cost_fits (N P : Nat) :
    8 + discovery.Link.absent_install_cost N ≤ discovery.Link.configured_install_cost N P := by
  have whole : discovery.Link.configured_install_cost N P =
    1 + (Link.ipv6_disabled.cost + (nd.is_multicast.cost + (8 + (1 +
      ((2 + N * (9 + 3 * N)) + ((1 + (8 + (12 + (1 + discovery.Link.configured_due_cost P)))) +
        (nd.Nd.own_capacity.cost + (nd.Nd.draw.cost + discovery.active_at.cost +
          Link.schedule.cost + discovery.Link.new_own.cost + 1 + 6)))))))) := rfl
  rw [whole]
  unfold discovery.Link.absent_install_cost
  omega

private theorem withdraw_absent_work (self : lm.State) (address : U128)
    (absent : fictionet_layer_link.nd.Nd.own_place lm.mem self.nd address = ok self.nd.own_len) :
    Bounded (discovery.Link.withdraw_own lm.mem self address) 9 := by
  unfold discovery.Link.withdraw_own
  apply Bounded.bind_tick (K := 8)
  apply Bounded.bind_dep (K₂ := 0) (nd.Nd.own_place_configured_work self.nd address)
  intro at_ c run
  have native := (nd.Nd.own_place.erase lm.mem self.nd address at_).mpr ⟨c, run⟩
  rw [absent] at native
  have same := Library.ok_inj native
  subst same
  rw [ite_eq_left rfl]
  exact Bounded.pure _

theorem discovery.Link.install_absent_work (self : lm.State) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (start : self.owed_start.val < 8)
    (ring : self.owed_len.val ≤ 8) (held : self.owed_len.val ≤ N)
    (absent : fictionet_layer_link.nd.Nd.own_place lm.mem self.nd address = ok self.nd.own_len) :
    Bounded (discovery.Link.install lm.mem self now address anycast)
      (discovery.Link.absent_install_cost N) := by
  unfold discovery.Link.absent_install_cost discovery.Link.install
  apply Bounded.bind_tick
  apply Bounded.bind (Link.ipv6_disabled.bounded lm.mem self)
  intro disabled
  apply Bounded.bind (nd.is_multicast.bounded address)
  intro group
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_dep (nd.Nd.own_place_configured_work self.nd address)
    intro prev c run
    have native := (nd.Nd.own_place.erase lm.mem self.nd address prev).mpr ⟨c, run⟩
    rw [absent] at native
    have same := Library.ok_inj native
    subst same
    rw [ite_eq_right (by scalar_tac)]
    apply (Bounded.bind_dep (K₁ := 0) (Bounded.pure _) _).mono (Nat.le_of_eq (Nat.zero_add _))
    intro keep c' keepRun
    obtain ⟨keepEq, _⟩ := run_pure_value_ok keepRun
    subst keepEq
    rw [ite_eq_right Bool.false_ne_true]
    apply Bounded.bind_dep (discovery.Link.drop_owed_na_configured_work self address N held)
    intro next c2 dropRun
    have dropNative := (discovery.Link.drop_owed_na.erase lm.mem self address next).mpr ⟨c2, dropRun⟩
    obtain ⟨out, outRun, frame, _⟩ := LinkLayerNdCore.drop_owed_na_spec self address start ring
    rw [outRun] at dropNative
    have e := Library.ok_inj dropNative
    subst next
    have ndEq : out.nd = self.nd := by
      have projected := congrArg (fun (s : lm.State) => s.nd) frame
      exact projected
    apply Bounded.bind (withdraw_absent_work out address (by rw [ndEq]; exact absent))
    intro updated
    apply Bounded.bind (nd.Nd.own_capacity.bounded lm.mem updated.nd)
    intro capacity
    clear frame outRun ndEq dropRun run native absent
    have owe := Link.owe_up_configured_work (lm := lm)
    bound_done_split

theorem discovery.Link.request_install_absent_work (self : lm.State) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (start : self.owed_start.val < 8)
    (ring : self.owed_len.val ≤ 8) (held : self.owed_len.val ≤ N)
    (absent : fictionet_layer_link.nd.Nd.own_place lm.mem self.nd address = ok self.nd.own_len) :
    Bounded (discovery.Link.request lm.mem self now (.Install address anycast none none))
      (1 + discovery.Link.absent_install_cost N) := by
  unfold discovery.Link.request
  apply Bounded.bind_tick
  exact discovery.Link.install_absent_work self now address anycast N start ring held absent

end fictionet_layer_link.Counted
