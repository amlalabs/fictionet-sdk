import FictionetStackCounted.kept_addrs4_loop
import LinkWork.AddressCalls

/-! # Work of finding the IPv4 addresses a configuration keeps -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

/-- The link as the stack holds it. -/
private abbrev StackLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

theorem kept_addrs4_loop_rounds_le (link : StackLink) (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize)
    (limit kept at_ : Usize) :
    Bounded (kept_addrs4_loop link addrs4 limit kept at_) ((limit.val - at_.val) * 7) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing kept at_ with
  | _ k ih =>
    subst hk
    rw [kept_addrs4_loop]
    bound_ite
    · rename_i more
      have inside : at_.val < limit.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at more
        exact more.1
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit inside
      have IH := fun kept => ih _ (by scalar_tac) kept nxt rfl
      clear ih
      have budget : (limit.val - at_.val) * 7 = 1 + (6 + (limit.val - nxt.val) * 7) := by
        have : limit.val - at_.val = 1 + (limit.val - nxt.val) := by scalar_tac
        rw [this]; omega
      rw [budget]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro cidr _
      apply Bounded.bind (fictionet_layer_link.Counted.Link.place4_configured_work link cidr.address)
      intro place
      bound_ite
      · exact Bounded.pure_le _ _
      · refine (Bounded.bind (K₁ := 0) (K₂ := (limit.val - nxt.val) * 7) ?_ fun kept1 => ?_).mono (by omega)
        · split
          · exact Bounded.liftT _
          · exact Bounded.pure_le _ _
        apply Bounded.bind_lift
        intro next run
        rw [hnxt] at run
        cases Library.ok_inj run
        exact IH kept1
    · exact Bounded.pure_le _ _

theorem kept_addrs4_work (link : StackLink) (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize)
    (few : limit.val ≤ 8) : Bounded (kept_addrs4 link addrs4 limit) 57 := by
  unfold kept_addrs4
  apply (Bounded.bind_tick (K := 56))
  exact (kept_addrs4_loop_rounds_le link addrs4 limit 0#usize 0#usize).mono (by
    have : (0#usize : Usize).val = 0 := rfl
    omega)

end fictionet_stack.Counted
