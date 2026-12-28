import FictionetCoreCounted.addresses_Cidr_impl_address
import FictionetCoreCounted.addresses_Cidr_impl_length
import FictionetLayerIpCounted.ADDRESSES
import FictionetLayerIpCounted.given_GivenAddrs_as_slice
import FictionetLayerIpCounted.given_GivenAddrs_holds_loop
import FictionetLayerIpCounted.given_GivenAddrs_of_loop
import FictionetLayerIpCounted.given_GivenAddrs_split_loop
import FictionetLayerIpCounted.given_same_address
import IpLayer.Top.Given.Lists
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work bounds for `GivenAddrs` helpers used by router ports

Every `GivenAddrs` holds at most 8 addresses, so `holds`, `of`, and `split`
each complete in a fixed constant number of counted steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_ip

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Slice returned by `GivenAddrs::as_slice` has length at most 8. -/
theorem given_addrs_as_slice_len_le (a : given.GivenAddrs)
    (s : Slice fictionet_core.addresses.Cidr) (c : Nat)
    (run : (Counted.given.GivenAddrs.as_slice a).run = ok (s, c)) : s.length ≤ 8 := by
  have native := (Counted.given.GivenAddrs.as_slice.erase a s).mpr ⟨c, run⟩
  obtain ⟨s', hs', hval⟩ := IpGiven.given_addrs_as_slice a
  rw [native] at hs'
  have heq : s = s' := Result.ok_injective hs'
  subst heq
  rw [Slice.length, hval, given.GivenAddrs.list, List.length_take]
  have hlen : a.view.val.length = 8 := a.view.property
  omega

/-- Round bound for `GivenAddrs::holds_loop`. -/
theorem given_addrs_holds_loop_rounds_le (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (i : Usize) :
    Bounded (Counted.given.GivenAddrs.holds_loop address own i)
      (((Slice.len own).val - i.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.same_address.cost)) := by
  generalize hk : (Slice.len own).val - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [Counted.given.GivenAddrs.holds_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (Slice.len own) (by scalar_tac)
      have IH : Bounded (Counted.given.GivenAddrs.holds_loop address own nxt)
          (((Slice.len own).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.given.same_address.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have haddr := fictionet_core.Counted.addresses.Cidr.impl.address.bounded
      have hsame := Counted.given.same_address.bounded
      bound_done
    · bound_done

/-- Constant step bound for `GivenAddrs::holds`. -/
noncomputable def givenAddrsHoldsCost : Nat :=
  1 + (Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      Counted.given.same_address.cost))

theorem given_addrs_holds_work (self : given.GivenAddrs)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.given.GivenAddrs.holds self address) givenAddrsHoldsCost := by
  unfold Counted.given.GivenAddrs.holds givenAddrsHoldsCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Counted.given.GivenAddrs.as_slice.bounded self)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self own c run
  exact (given_addrs_holds_loop_rounds_le address own 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have : (Slice.len own).val *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.same_address.cost) ≤
        8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.same_address.cost) := Nat.mul_le_mul_right _ hmul
    omega)

/-- Round bound for `GivenAddrs::of_loop`. -/
theorem given_addrs_of_loop_rounds_le (cidrs : Slice fictionet_core.addresses.Cidr)
    (list : given.GivenAddrs) (i : Usize) :
    Bounded (Counted.given.GivenAddrs.of_loop cidrs list i) ((Slice.len cidrs).val - i.val) := by
  generalize hk : (Slice.len cidrs).val - i.val = k
  induction k using Nat.strong_induction_on generalizing list i with
  | _ k ih =>
    subst hk
    rw [Counted.given.GivenAddrs.of_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (Slice.len cidrs) (by scalar_tac)
      have IH : ∀ l, Bounded (Counted.given.GivenAddrs.of_loop cidrs l nxt)
          ((Slice.len cidrs).val - nxt.val) :=
        fun l => ih _ (by scalar_tac) l nxt rfl
      clear ih
      bound_done
    · bound_done

/-- Constant step bound for `GivenAddrs::of`. -/
noncomputable def givenAddrsOfCost : Nat :=
  1 + (Counted.given.IFACE_MAX_ADDR_COUNT.cost + 8)

theorem given_addrs_of_work (cidrs : Slice fictionet_core.addresses.Cidr) :
    Bounded (Counted.given.GivenAddrs.of cidrs) givenAddrsOfCost := by
  unfold Counted.given.GivenAddrs.of givenAddrsOfCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep Counted.given.IFACE_MAX_ADDR_COUNT.bounded
  intro lim c run
  have hlim : lim = 8#usize := by
    have native := (Counted.given.IFACE_MAX_ADDR_COUNT.erase lim).mpr ⟨c, run⟩
    rw [IpGiven.addr_count] at native
    exact (Result.ok_injective native).symm
  bound_ite
  · exact Bounded.pure_le _ _
  · rename_i hng
    have hle : (Slice.len cidrs).val ≤ 8 := by subst hlim; scalar_tac
    exact (Bounded.bind (given_addrs_of_loop_rounds_le cidrs given.GivenAddrs.NONE 0#usize)
      fun _ => Bounded.pure _).mono (by omega)

/-- Round bound for `GivenAddrs::split_loop`. -/
theorem given_addrs_split_loop_rounds_le (v4 : Std.Array Cidr4 8#usize) (n4 : Usize)
    (v6 : Std.Array Cidr6 8#usize) (n6 : Usize) (own : Slice fictionet_core.addresses.Cidr)
    (i : Usize) :
    Bounded (Counted.given.GivenAddrs.split_loop v4 n4 v6 n6 own i)
      (((Slice.len own).val - i.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.IFACE_MAX_ADDR_COUNT.cost +
          fictionet_core.Counted.addresses.Cidr.impl.length.cost)) := by
  generalize hk : (Slice.len own).val - i.val = k
  induction k using Nat.strong_induction_on generalizing v4 n4 v6 n6 i with
  | _ k ih =>
    subst hk
    rw [Counted.given.GivenAddrs.split_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (Slice.len own) (by scalar_tac)
      have IH : ∀ a4 m4 a6 m6, Bounded (Counted.given.GivenAddrs.split_loop a4 m4 a6 m6 own nxt)
          (((Slice.len own).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.given.IFACE_MAX_ADDR_COUNT.cost +
              fictionet_core.Counted.addresses.Cidr.impl.length.cost)) :=
        fun a4 m4 a6 m6 => ih _ (by scalar_tac) a4 m4 a6 m6 nxt rfl
      clear ih
      have haddr := fictionet_core.Counted.addresses.Cidr.impl.address.bounded
      have hmax := Counted.given.IFACE_MAX_ADDR_COUNT.bounded
      have hlen := fictionet_core.Counted.addresses.Cidr.impl.length.bounded
      bound_done_split
    · bound_done

/-- Constant step bound for `GivenAddrs::split`. -/
noncomputable def givenAddrsSplitCost : Nat :=
  1 + (Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      Counted.given.IFACE_MAX_ADDR_COUNT.cost +
      fictionet_core.Counted.addresses.Cidr.impl.length.cost))

theorem given_addrs_split_work (self : given.GivenAddrs) :
    Bounded (Counted.given.GivenAddrs.split self) givenAddrsSplitCost := by
  unfold Counted.given.GivenAddrs.split givenAddrsSplitCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (Counted.given.GivenAddrs.as_slice.bounded self)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self own c run
  exact (given_addrs_split_loop_rounds_le _ 0#usize _ 0#usize own 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have : (Slice.len own).val *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.IFACE_MAX_ADDR_COUNT.cost +
          fictionet_core.Counted.addresses.Cidr.impl.length.cost) ≤
        8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.given.IFACE_MAX_ADDR_COUNT.cost +
          fictionet_core.Counted.addresses.Cidr.impl.length.cost) := Nat.mul_le_mul_right _ hmul
    omega)

end RouterProofs.Work.Interface
