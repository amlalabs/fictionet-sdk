import RouterProofs.Work.Interface.Scans
import RouterProofs.Work.Interface.GivenAddrs
import RouterProofs.Work.Places
import RouterProofs.Effect.Places.Config
import FictionetRouterCounted.interface_Used_withdraw
import FictionetRouterCounted.interface_Used_install
import FictionetRouterCounted.interface_Used_replace_loop0
import FictionetRouterCounted.interface_Used_answer_broadcasts_loop
import FictionetRouterCounted.interface_Used_set_ip_addrs
import FictionetRouterCounted.interface_LinkSecrets
import FictionetRouterCounted.interface_Port_new
import FictionetRouterCounted.interface_Used_unanswered_loop
import FictionetRouterCounted.kinds_may_hold
import FictionetCoreCounted.addresses_Cidr_impl_address
import FictionetLayerIpCounted.mask4
import FictionetLayerIpCounted.icmp_Limit_new
import FictionetLayerLinkCounted.station_allowed
import FictionetLayerLinkCounted.Medium
import FictionetStackCounted.device_DeviceCapabilities_ip_mtu
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work bounds for port setup, address updates, and timer draining in `interface`

Counted step bounds for `Used::withdraw`, `Used::install`, `Used::replace`,
`Used::answer_broadcasts`, `Used::set_ip_addrs`, `Port::new`, and
`Used::unanswered`, parameterized cleanly by the `Link` layer step bounds on
`RouterLink` arenas. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Type alias for a router port's `Link` state. -/
abbrev PlacesLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.RouterLink (Std.Array U32 4#usize)
    (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 8#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Step bound for `Used::withdraw`, given a bound `Kcall` on `Link::call`. -/
theorem used_withdraw_work {D : Type _} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) {Kcall : Nat}
    (hcall : ∀ call, Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem
      self.link now call) Kcall) :
    Bounded (Counted.interface.Used.withdraw self now address) (1 + Kcall) := by
  unfold Counted.interface.Used.withdraw
  apply Bounded.bind_tick
  cases address with
  | V4 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro _ _
    exact (Bounded.bind (hcall _) fun _ => Bounded.pure _).mono (by omega)
  | V6 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro _ _
    exact (Bounded.bind (hcall _) fun _ => Bounded.pure _).mono (by omega)

/-- Step bound for `Used::install`, given a bound `Kcall` on `Link::call`. -/
theorem used_install_work {D : Type _} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (anycast : Bool) {Kcall : Nat}
    (hcall : ∀ call, Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem
      self.link now call) Kcall) :
    Bounded (Counted.interface.Used.install self now address anycast) (1 + Kcall) := by
  unfold Counted.interface.Used.install
  apply Bounded.bind_tick
  cases address with
  | V4 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro _ _
    exact (Bounded.bind (hcall _) fun _ => Bounded.pure _).mono (by omega)
  | V6 _ =>
    simp only [Counted.c_bind_assoc, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro _ _
    exact (Bounded.bind (hcall _) fun _ => Bounded.pure _).mono (by omega)

/-- Per-round cost of `Used::replace_loop0` for slices of length at most 8. -/
noncomputable def replaceLoop0StepCost (Kcall : Nat) : Nat :=
  1 + (fictionet_core.Counted.addresses.Cidr.impl.address.cost +
    (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
    (1 + Kcall) +
    Counted.kinds.anycast_of.cost +
    (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
    (1 + 8 * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) +
    (1 + Kcall))

/-- Round bound for `Used::replace_loop0`. -/
theorem used_replace_loop0_rounds_le {D : Type _} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize) {Kcall : Nat}
    (hold : old.length ≤ 8) (hnew : new.length ≤ 8)
    (hcall : ∀ (u : interface.Used D) call,
      Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem u.link now call) Kcall) :
    Bounded (Counted.interface.Used.replace_loop0 self now old new at_)
      (((Slice.len old).val - at_.val) * replaceLoop0StepCost Kcall) := by
  generalize hk : (Slice.len old).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.replace_loop0]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len old) (by scalar_tac)
      have IH : ∀ u, Bounded (Counted.interface.Used.replace_loop0 u now old new nxt)
          (((Slice.len old).val - nxt.val) * replaceLoop0StepCost Kcall) :=
        fun u => ih _ (by scalar_tac) u nxt rfl
      clear ih
      have haddr := fictionet_core.Counted.addresses.Cidr.impl.address.bounded
      have hln : ∀ a, Bounded (Counted.interface.listed new a)
          (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same.cost)) := fun a =>
        (listed_work new a).mono (by
          have := Nat.mul_le_mul_right
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost) hnew; omega)
      have hlo : ∀ a, Bounded (Counted.interface.listed old a)
          (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same.cost)) := fun a =>
        (listed_work old a).mono (by
          have := Nat.mul_le_mul_right
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost) hold; omega)
      have hlan : ∀ a, Bounded (Counted.interface.lists_anycast new a)
          (1 + 8 * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) := fun a =>
        (lists_anycast_work new a).mono (by
          have := Nat.mul_le_mul_right
            (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost) hnew; omega)
      have hw : ∀ u a, Bounded (Counted.interface.Used.withdraw u now a) (1 + Kcall) :=
        fun u a => used_withdraw_work u now a (hcall u)
      have hany := Counted.kinds.anycast_of.bounded
      rw [show (Slice.len old).val - at_.val = 1 + ((Slice.len old).val - nxt.val) by scalar_tac,
        Nat.add_mul, Nat.one_mul]
      unfold replaceLoop0StepCost at IH ⊢
      bound_done_split
    · bound_done

/-- Per-round cost of `Used::replace_loop1` for slices of length at most 8. -/
noncomputable def replaceLoop1StepCost (Kcall : Nat) : Nat :=
  1 + (fictionet_core.Counted.addresses.Cidr.impl.address.cost +
    (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
    (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
    (1 + Kcall) +
    Counted.kinds.anycast_of.cost +
    (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) +
    (1 + Kcall))

/-- Round bound for `Used::replace_loop1`. -/
theorem used_replace_loop1_rounds_le {D : Type _} (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize) {Kcall : Nat}
    (hold : old.length ≤ 8) (hnew : new.length ≤ 8)
    (hcall : ∀ (u : interface.Used D) call,
      Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem u.link now call) Kcall) :
    Bounded (Counted.interface.Used.replace_loop1 self now old new at_)
      (((Slice.len new).val - at_.val) * replaceLoop1StepCost Kcall) := by
  generalize hk : (Slice.len new).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.replace_loop1]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len new) (by scalar_tac)
      have IH : ∀ u, Bounded (Counted.interface.Used.replace_loop1 u now old new nxt)
          (((Slice.len new).val - nxt.val) * replaceLoop1StepCost Kcall) :=
        fun u => ih _ (by scalar_tac) u nxt rfl
      clear ih
      have hlo : ∀ a, Bounded (Counted.interface.listed old a)
          (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same.cost)) := fun a =>
        (listed_work old a).mono (by
          have := Nat.mul_le_mul_right
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost) hold; omega)
      have hln : ∀ a, Bounded (Counted.interface.listed new a)
          (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same.cost)) := fun a =>
        (listed_work new a).mono (by
          have := Nat.mul_le_mul_right
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost) hnew; omega)
      have hi : ∀ u a b, Bounded (Counted.interface.Used.install u now a b) (1 + Kcall) :=
        fun u a b => used_install_work u now a b (hcall u)
      have hany := Counted.kinds.anycast_of.bounded
      have hrem : (Slice.len new).val - at_.val = ((Slice.len new).val - nxt.val) + 1 := by scalar_tac
      have hpos : 1 ≤ ((Slice.len new).val - at_.val) * replaceLoop1StepCost Kcall := by
        rw [hrem, Nat.add_mul, Nat.one_mul]; unfold replaceLoop1StepCost; omega
      refine Bounded.bind_tick_sub ?_ hpos
      apply Bounded.bind_lift
      intro gc _
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded gc) ?_ (by
        rw [hrem, Nat.add_mul, Nat.one_mul]; unfold replaceLoop1StepCost; omega)
      intro address _ _
      refine Bounded.bind_sub (hlo address) ?_ (by
        rw [hrem, Nat.add_mul, Nat.one_mul]; unfold replaceLoop1StepCost; omega)
      intro b _ _
      apply Bounded.bind_lift
      intro prefixSlice hpref
      have hplen : prefixSlice.length ≤ 8 := by
        have hle : prefixSlice.length ≤ new.length := by
          simp only [core.slice.index.Slice.index,
            core.slice.index.SliceIndexRangeToUsizeSlice.index] at hpref
          split at hpref
          · have heq := Result.ok_injective hpref; subst heq; simp [Slice.length]
          · simp at hpref
        omega
      have hlpref : Bounded (Counted.interface.listed prefixSlice address)
          (1 + 8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
            Counted.kinds.same.cost)) :=
        (listed_work prefixSlice address).mono (by
          have := Nat.mul_le_mul_right
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost) hplen; omega)
      rw [hrem, Nat.add_mul, Nat.one_mul]
      unfold replaceLoop1StepCost at IH ⊢
      bound_done_split
    · bound_done

/-- Constant step bound for `Used::replace`. -/
noncomputable def usedReplaceCost (Kcall : Nat) : Nat :=
  1 + (2 * fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * replaceLoop0StepCost Kcall + 8 * replaceLoop1StepCost Kcall)

theorem used_replace_work {D : Type _} (self : interface.Used D) (now : U64)
    (own : fictionet_layer_ip.given.GivenAddrs) {Kcall : Nat}
    (hcall : ∀ (u : interface.Used D) call,
      Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem u.link now call) Kcall) :
    Bounded (Counted.interface.Used.replace self now own) (usedReplaceCost Kcall) := by
  unfold Counted.interface.Used.replace usedReplaceCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
    ?_ (by omega)
  intro old c1 run1
  have hold := given_addrs_as_slice_len_le self.own old c1 run1
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded own)
    ?_ (by omega)
  intro new c2 run2
  have hnew := given_addrs_as_slice_len_le own new c2 run2
  refine Bounded.bind_sub
    ((used_replace_loop0_rounds_le self now old new 0#usize hold hnew hcall).mono (by
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero]
      have h1 : (Slice.len old).val ≤ 8 := by simpa [Slice.len_val] using hold
      have := Nat.mul_le_mul_right (replaceLoop0StepCost Kcall) h1; omega)) ?_ (by omega)
  intro self1 _ _
  exact (Bounded.bind
    ((used_replace_loop1_rounds_le self1 now old new 0#usize hold hnew hcall).mono (by
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero]
      have h2 : (Slice.len new).val ≤ 8 := by simpa [Slice.len_val] using hnew
      have := Nat.mul_le_mul_right (replaceLoop1StepCost Kcall) h2; omega))
    fun _ => Bounded.pure _).mono (by omega)

/-- Tighter constant step bound for `Used::replace` when `self.own` is empty (as in `Port::new`). -/
noncomputable def usedReplaceEmptyCost (Kcall : Nat) : Nat :=
  1 + (2 * fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * replaceLoop1StepCost Kcall)

theorem used_replace_empty_work {D : Type _} (self : interface.Used D) (now : U64)
    (own : fictionet_layer_ip.given.GivenAddrs) {Kcall : Nat}
    (hempty : self.own = fictionet_layer_ip.given.GivenAddrs.NONE)
    (hcall : ∀ (u : interface.Used D) call,
      Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem u.link now call) Kcall) :
    Bounded (Counted.interface.Used.replace self now own) (usedReplaceEmptyCost Kcall) := by
  unfold Counted.interface.Used.replace usedReplaceEmptyCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
    ?_ (by omega)
  intro old c1 run1
  have hold0 : old.length = 0 := by
    have native := (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.erase self.own old).mpr
      ⟨c1, run1⟩
    obtain ⟨s', hs', hval⟩ := IpGiven.given_addrs_as_slice self.own
    rw [native] at hs'
    obtain rfl := Result.ok_injective hs'
    rw [Slice.length, hval, hempty, fictionet_layer_ip.given.GivenAddrs.list]
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [fictionet_layer_ip.given.GivenAddrs.NONE, hzero, List.take_zero, List.length_nil]
  have hold : old.length ≤ 8 := by omega
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded own)
    ?_ (by omega)
  intro new c2 run2
  have hnew := given_addrs_as_slice_len_le own new c2 run2
  refine Bounded.bind_sub (K₁ := 0)
    ((used_replace_loop0_rounds_le self now old new 0#usize hold hnew hcall).mono (by
      have hzero : (0#usize : Usize).val = 0 := rfl
      have hlen0 : (Slice.len old).val = 0 := by simpa [Slice.len_val] using hold0
      simp only [hzero, hlen0, Nat.sub_zero, Nat.zero_mul, Nat.le_refl])) ?_ (by omega)
  intro self1 _ _
  exact (Bounded.bind
    ((used_replace_loop1_rounds_le self1 now old new 0#usize hold hnew hcall).mono (by
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero]
      have h2 : (Slice.len new).val ≤ 8 := by simpa [Slice.len_val] using hnew
      have := Nat.mul_le_mul_right (replaceLoop1StepCost Kcall) h2; omega))
    fun _ => Bounded.pure _).mono (by omega)

/-- Round bound for `Used::answer_broadcasts_loop`. -/
theorem answer_broadcasts_loop_rounds_le (v4 : Slice fictionet_layer_ip.Cidr4)
    (broadcasts : Std.Array U32 4#usize) (count at_ : Usize) :
    Bounded (Counted.interface.Used.answer_broadcasts_loop v4 broadcasts count at_)
      (((Slice.len v4).val - at_.val) * (1 + fictionet_layer_ip.Counted.mask4.cost)) := by
  generalize hk : (Slice.len v4).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing broadcasts count at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.answer_broadcasts_loop]
    apply Bounded.bind_lift
    intro _ _
    dsimp only
    bound_ite
    · rename_i h
      have hlt : at_.val < (Slice.len v4).val := by scalar_tac
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len v4) hlt
      have IH : ∀ b c, Bounded (Counted.interface.Used.answer_broadcasts_loop v4 b c nxt)
          (((Slice.len v4).val - nxt.val) * (1 + fictionet_layer_ip.Counted.mask4.cost)) :=
        fun b c => ih _ (by scalar_tac) b c nxt rfl
      clear ih
      have hm := fictionet_layer_ip.Counted.mask4.bounded
      rw [show (Slice.len v4).val - at_.val = 1 + ((Slice.len v4).val - nxt.val) by scalar_tac,
        Nat.add_mul, Nat.one_mul]
      bound_done_split
    · bound_done

/-- Step bound for `Used::answer_broadcasts`, given a bound `Kbcast` on `Link::set_ipv4_broadcasts`. -/
theorem used_answer_broadcasts_work {D : Type _} (self : interface.Used D)
    (v4 : Slice fictionet_layer_ip.Cidr4) {Kbcast : Nat}
    (hbcast : ∀ s : Slice U32, s.length ≤ 4 →
      Bounded (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Effect.Places.placesMem
        self.link s) Kbcast) :
    Bounded (Counted.interface.Used.answer_broadcasts self v4)
      (1 + v4.length * (1 + fictionet_layer_ip.Counted.mask4.cost) + Kbcast) := by
  unfold Counted.interface.Used.answer_broadcasts
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (answer_broadcasts_loop_rounds_le v4 _ 0#usize 0#usize) ?_
    (by
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero, Slice.len_val]
      omega)
  intro p _ _
  rcases p with ⟨bcast, cnt⟩
  apply Bounded.bind_lift
  intro s hs
  have hslen : s.length ≤ 4 := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs
    split at hs
    · have heq := Result.ok_injective hs
      subst heq
      simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice, bcast.property]
      scalar_tac
    · simp at hs
  exact (Bounded.bind (hbcast s hslen) fun _ => Bounded.pure _).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero, Slice.len_val]
    omega)

/-- Step bound for `Used::set_ip_addrs`, parameterized by `may_hold`, `Link::call`, and
`Link::set_ipv4_broadcasts` bounds (all constant because at most 8 addresses are accepted). -/
noncomputable def usedSetIpAddrsCost (Kmay Kcall Kbcast : Nat) : Nat :=
  1 + (givenAddrsOfCost + givenAddrsSplitCost +
    fictionet_layer_link.Counted.Link.ipv6_disabled.cost + Kmay +
    usedReplaceCost Kcall +
    (1 + 4 * (1 + fictionet_layer_ip.Counted.mask4.cost) + Kbcast))

theorem used_set_ip_addrs_work {D : Type _} (self : interface.Used D) (now : U64)
    (cidrs : Slice fictionet_core.addresses.Cidr) {Kmay Kcall Kbcast : Nat}
    (hmay : ∀ (s4 : Slice fictionet_layer_ip.Cidr4) (s6 : Slice fictionet_layer_ip.Cidr6),
      s4.length ≤ 4 → s6.length ≤ 4 → Bounded (Counted.kinds.may_hold s4 s6) Kmay)
    (hcall : ∀ (u : interface.Used D) call,
      Bounded (fictionet_layer_link.Counted.Link.call Effect.Places.placesMem u.link now call) Kcall)
    (hbcast : ∀ (u : interface.Used D) (s : Slice U32), s.length ≤ 4 →
      Bounded (fictionet_layer_link.Counted.Link.set_ipv4_broadcasts Effect.Places.placesMem
        u.link s) Kbcast) :
    Bounded (Counted.interface.Used.set_ip_addrs self now cidrs)
      (usedSetIpAddrsCost Kmay Kcall Kbcast) := by
  unfold Counted.interface.Used.set_ip_addrs usedSetIpAddrsCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (given_addrs_of_work cidrs) ?_ (by omega)
  intro o _ _
  cases o with
  | none => exact Bounded.pure_le _ _
  | some own =>
    refine Bounded.bind_sub (given_addrs_split_work own) ?_ (by omega)
    intro sp _ _
    rcases sp with ⟨v4, n4, v6, n6⟩
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.ipv6_disabled.bounded Effect.Places.placesMem self.link)
      ?_ (by omega)
    intro dis _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · rename_i hok
      have hn4 : n4.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT,
          fictionet_layer_link.ADDRESSES] at hok
        scalar_tac
      have hn6 : n6.val ≤ 4 := by
        simp only [fictionet_layer_link.memory.Config.DEFAULT,
          fictionet_layer_link.nd.ADDRESSES6] at hok
        scalar_tac
      apply Bounded.bind_lift
      intro s2 hs2
      have hs2len : s2.length ≤ 4 := by
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs2
        split at hs2
        · have heq := Result.ok_injective hs2; subst heq
          simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
            v4.property]; omega
        · simp at hs2
      apply Bounded.bind_lift
      intro s3 hs3
      have hs3len : s3.length ≤ 4 := by
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs3
        split at hs3
        · have heq := Result.ok_injective hs3; subst heq
          simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
            v6.property]; omega
        · simp at hs3
      refine Bounded.bind_sub (hmay s2 s3 hs2len hs3len) ?_ (by omega)
      intro b1 _ _
      bound_ite
      · refine Bounded.bind_sub (used_replace_work self now own hcall) ?_ (by omega)
        intro self1 _ _
        exact (Bounded.bind (used_answer_broadcasts_work self1 s2 (hbcast self1))
          fun _ => Bounded.pure _).mono (by
            have := Nat.mul_le_mul_right (1 + fictionet_layer_ip.Counted.mask4.cost) hs2len
            omega)
      · exact Bounded.pure_le _ _

/-- Constant step bound for `Port::new`, given bounds `Knew` on `Link::new` and `Kset` on
`Used::set_ip_addrs`. -/
noncomputable def portNewCost (Knew Kset : Nat) : Nat :=
  1 + (1 + (fictionet_layer_link.Counted.station_allowed.cost +
    fictionet_stack.Counted.device.DeviceCapabilities.ip_mtu.cost +
    Counted.places.CONFIG.cost + fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.cost +
    Counted.interface.LinkSecrets.into_sources.cost +
    Knew + fictionet_layer_ip.Counted.icmp.Limit.new.cost + Kset))

theorem port_new_work {D : Type _} (driver : fictionet_stack.device.Device D)
    (device : D) (hw : fictionet_net.address.HardwareAddress)
    (secrets : interface.LinkSecrets) (ip_addrs : Slice fictionet_core.addresses.Cidr)
    {Knew Kset : Nat}
    (hnew : ∀ cfg arenas med st srcs mtu,
      Bounded (fictionet_layer_link.Counted.Link.new Effect.Places.placesMem cfg arenas med st
        srcs mtu) Knew)
    (hset : ∀ u : interface.Used D,
      Bounded (Counted.interface.Used.set_ip_addrs u 0#u64 ip_addrs) Kset) :
    Bounded (Counted.interface.Port.new driver device hw secrets ip_addrs)
      (portNewCost Knew Kset) := by
  unfold Counted.interface.Port.new portNewCost
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro caps _
  have hsa := fictionet_layer_link.Counted.station_allowed.bounded
  have him := fictionet_stack.Counted.device.DeviceCapabilities.ip_mtu.bounded caps
  have hcfg := Counted.places.CONFIG.bounded
  have hemp := fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.bounded
  have hsec := Counted.interface.LinkSecrets.into_sources.bounded secrets
  have hlim := fictionet_layer_ip.Counted.icmp.Limit.new.bounded
  cases caps.medium <;> cases hw <;> bound_done_split

/-- Step bound for `Used::unanswered_loop`, given a bound `Kpull` on `Link::pull` and a
measure `rank : PlacesLink → Nat` strictly decreasing on every non-unreachable `Pulled.Up`. -/
theorem used_unanswered_loop_work {D : Type _} (now : U64) (self : interface.Used D)
    {Kpull : Nat} (rank : PlacesLink → Nat)
    (hpull : ∀ l : PlacesLink,
      Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now) Kpull)
    (hdec : ∀ l report l' c,
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now).run = ok ((.Up report, l'), c) →
      (∀ au, report ≠ .Unreachable au) → rank l' < rank l) :
    Bounded (Counted.interface.Used.unanswered_loop now self)
      ((rank self.link + 1) * (Kpull + 1)) := by
  generalize hk : rank self.link = k
  induction k using Nat.strong_induction_on generalizing self with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.unanswered_loop]
    have hsplit : (rank self.link + 1) * (Kpull + 1) = Kpull + (1 + rank self.link * (Kpull + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsplit]
    apply Bounded.bind_dep (hpull self.link)
    intro p c run
    rcases p with ⟨pulled, l⟩
    cases pulled with
    | Up report =>
      apply Bounded.bind_tick
      cases report with
      | Unreachable au => exact Bounded.pure_le _ _
      | Packet _ =>
        have hlt := hdec self.link _ l c run (fun _ h => by cases h)
        exact (ih (rank l) hlt { self with link := l } rfl).mono (by
          have hle : rank l + 1 ≤ rank self.link := hlt
          have := Nat.mul_le_mul_right (Kpull + 1) hle; omega)
      | Address _ =>
        have hlt := hdec self.link _ l c run (fun _ h => by cases h)
        exact (ih (rank l) hlt { self with link := l } rfl).mono (by
          have hle : rank l + 1 ≤ rank self.link := hlt
          have := Nat.mul_le_mul_right (Kpull + 1) hle; omega)
      | Parameters _ =>
        have hlt := hdec self.link _ l c run (fun _ h => by cases h)
        exact (ih (rank l) hlt { self with link := l } rfl).mono (by
          have hle : rank l + 1 ≤ rank self.link := hlt
          have := Nat.mul_le_mul_right (Kpull + 1) hle; omega)
    | Taken => exact Bounded.pure_le _ _
    | Nothing => exact Bounded.pure_le _ _

/-- Step bound for `Used::unanswered`. -/
theorem used_unanswered_work {D : Type _} (self : interface.Used D) (now : U64)
    {Kpull : Nat} (rank : PlacesLink → Nat)
    (hpull : ∀ l : PlacesLink,
      Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now) Kpull)
    (hdec : ∀ l report l' c,
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now).run = ok ((.Up report, l'), c) →
      (∀ au, report ≠ .Unreachable au) → rank l' < rank l) :
    Bounded (Counted.interface.Used.unanswered self now)
      (1 + (rank self.link + 1) * (Kpull + 1)) := by
  unfold Counted.interface.Used.unanswered
  apply Bounded.bind_tick
  refine (Bounded.bind (K₂ := 0) (used_unanswered_loop_work now self rank hpull hdec) ?_).mono
    (by omega)
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact Bounded.pure _

end RouterProofs.Work.Interface
