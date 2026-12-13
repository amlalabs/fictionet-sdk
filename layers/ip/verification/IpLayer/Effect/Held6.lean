import IpLayer.Lemmas.Wire

/-! # `held6`: the IPv6 table `Ip::build` holds from the start

`held6 addresses gateway` configures the first `CONFIGURED6` (eight) of
`addresses`, each assigned, with the configured router `gateway` and no router
named by the link (`held6_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerSix

/-- `CONFIGURED6` is eight. -/
theorem configured6_eq : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 ADDRESSES
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv]
  congr 1
  scalar_tac

/-- `held6`'s loop configures the addresses from `at` up to the first eight,
each assigned, and keeps the rest of the table. -/
theorem held6_loop_spec (addresses : Slice Cidr6) :
    ∀ (fuel : Nat) (six : Configured6) («at» : Usize), «at».val ≤ min addresses.length 8 →
      min addresses.length 8 - «at».val = fuel →
      six.addresses.val.take «at».val = addresses.val.take «at».val →
      six.assigned.val.take «at».val = List.replicate «at».val true →
      ∃ six' at', held6_loop addresses six «at» = ok (six', at') ∧
        at'.val = min addresses.length 8 ∧
        six'.addresses.val.take at'.val = addresses.val.take at'.val ∧
        six'.assigned.val.take at'.val = List.replicate at'.val true ∧
        six'.len = six.len ∧ six'.gateway = six.gateway ∧ six'.router = six.router ∧
        six'.changes = six.changes := by
  intro fuel
  induction fuel with
  | zero =>
    intro six «at» hle rest haddr hasg
    rw [held6_loop]
    rw [configured6_eq, bind_ok, ite_eq_right (by scalar_tac)]
    exact ⟨six, «at», rfl, by omega, haddr, hasg, rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro six «at» hle rest haddr hasg
    rw [held6_loop]
    rw [configured6_eq, bind_ok, ite_eq_left (by scalar_tac)]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec addresses «at» (by scalar_tac))
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec six.addresses «at» x (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.update_spec six.assigned «at» true (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := «at») (y := 1#usize) (by scalar_tac))
    rw [hx, bind_ok, ha, bind_ok, hb, bind_ok, hnext, bind_ok]
    have hn : next.val = «at».val + 1 := by scalar_tac
    have hlen6 : six.addresses.val.length = 8 := six.addresses.property
    have hlenb : six.assigned.val.length = 8 := six.assigned.property
    refine ih { six with addresses := a, assigned := b } next (by scalar_tac) (by scalar_tac) ?_ ?_
    · show a.val.take next.val = addresses.val.take next.val
      rw [hav, Array.set_val_eq, hn, List.take_add_one, List.take_add_one,
        List.take_set_of_le (Nat.le_refl _), haddr, List.getElem?_set_self (by scalar_tac)]
      congr 1
      rw [hxv, List.getElem?_eq_getElem (by scalar_tac)]
    · show b.val.take next.val = List.replicate next.val true
      rw [hbv, Array.set_val_eq, hn, List.take_add_one, List.take_set_of_le (Nat.le_refl _), hasg,
        List.getElem?_set_self (by scalar_tac), List.replicate_succ']
      rfl

/-- What `held6` returns: the first eight addresses, each assigned, the
configured router `gateway`, and no router named by the link. -/
theorem held6_spec {addresses : Slice Cidr6} {gateway : U128} {six : Configured6}
    (h : held6 addresses gateway = ok six) :
    six.len.val = min addresses.length 8 ∧
      six.addresses.val.take six.len.val = addresses.val.take six.len.val ∧
      six.assigned.val.take six.len.val = List.replicate six.len.val true ∧
      six.gateway = gateway ∧ six.router = 0#u128 := by
  unfold held6 at h
  obtain ⟨six', at', hloop, hat, haddr, hasg, -, -, hrouter, -⟩ :=
    held6_loop_spec addresses (min addresses.length 8) NO_CONFIGURED6 0#usize (by simp) (by simp)
      (by simp) (by simp)
  rw [hloop, bind_ok] at h
  have h' : ({ six' with len := at', gateway := gateway } : Configured6) = six := by
    change ok ({ six' with len := at', gateway := gateway } : Configured6) = ok six at h
    rw [Result.ok.injEq] at h
    exact h
  subst h'
  refine ⟨hat, haddr, hasg, rfl, ?_⟩
  rw [hrouter]
  unfold NO_CONFIGURED6
  rfl

end IpLayerSix
