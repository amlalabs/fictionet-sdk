import FictionetRouter.Groups.kinds_same
import FictionetRouter.Groups.kinds_same_family
import FictionetRouter.Groups.kinds_is_broadcast_of
import FictionetCore.Groups.addresses_Cidr_contains
import FictionetRouter.Groups.kinds_is_v4
import FictionetRouter.Groups.kinds_is_link_local
import FictionetRouter.Groups.kinds_is_group_of_routers
import FictionetRouter.Groups.kinds_anycast_of
import FictionetRouter.Groups.kinds_is_group
import FictionetRouter.Groups.kinds_may_hold
import FictionetRouter.Groups.kinds_is_unicast
import FictionetRouter.Groups.kinds_is_group_of_link
import IpLayer.Top.HostAddresses
import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Lemmas.Host.IsDirect4Loop
import CoreProofs.Lemmas.Loop.For

/-! # Totality lemmas for `kinds`

Every address and prefix predicate in `router/src/kinds.rs` always returns. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Kinds

private theorem ok_of_wp {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v := by
  cases m with
  | ret a => exact ⟨a, rfl⟩
  | vis _ _ => simp at h
  | div => simp at h

theorem same_ok (a b : fictionet_core.addresses.Address) :
    ∃ r, kinds.same a b = ok r := by
  unfold kinds.same
  cases a <;> cases b <;> (simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩)

theorem same_family_ok (a b : fictionet_core.addresses.Address) :
    ∃ r, kinds.same_family a b = ok r := by
  unfold kinds.same_family
  cases a <;> cases b <;> exact ⟨_, rfl⟩

theorem cidr_contains_ok (own : fictionet_core.addresses.Cidr)
    (a : fictionet_core.addresses.Address) :
    ∃ r, fictionet_core.addresses.Cidr.contains own a = ok r := by
  unfold fictionet_core.addresses.Cidr.contains
  cases own.address with
  | V4 _ =>
    cases a with
    | V4 _ => simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩
    | V6 _ => exact ⟨false, rfl⟩
  | V6 _ =>
    cases a with
    | V4 _ => exact ⟨false, rfl⟩
    | V6 _ => simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩

theorem is_broadcast_of_ok (own : fictionet_core.addresses.Cidr)
    (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_broadcast_of own a = ok r := by
  unfold kinds.is_broadcast_of
  cases a with
  | V4 arr =>
    obtain ⟨m, hm⟩ := ok_of_wp (IpLayerHost.mask4_spec own.length)
    obtain ⟨c, hc⟩ := cidr_contains_ok own (.V4 arr)
    simp only [fictionet_core.addresses.Cidr.impl.length, hm, hc, lift, Std.bind_ok]
    exact ⟨_, rfl⟩
  | V6 _ => exact ⟨false, rfl⟩

theorem is_v4_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_v4 a = ok r := by
  unfold kinds.is_v4
  cases a <;> exact ⟨_, rfl⟩

theorem is_link_local_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_link_local a = ok r := by
  unfold kinds.is_link_local
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    simp only [h0, h1, Std.bind_ok]
    exact ⟨_, rfl⟩
  | V6 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    simp only [h0, h1, lift, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem is_group_of_routers_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_group_of_routers a = ok r := by
  unfold kinds.is_group_of_routers
  cases a with
  | V4 _ => exact ⟨false, rfl⟩
  | V6 arr =>
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem anycast_of_ok (own : fictionet_core.addresses.Cidr) :
    ∃ r, kinds.anycast_of own = ok r := by
  unfold kinds.anycast_of
  simp only [fictionet_core.addresses.Cidr.impl.address, Std.bind_ok]
  cases own.address with
  | V4 _ => exact ⟨none, rfl⟩
  | V6 _ =>
    simp only [fictionet_core.addresses.Cidr.impl.length, Std.bind_ok]
    by_cases hlt : own.length < 127#u8
    · obtain ⟨m, hm⟩ := ok_of_wp (IpLayerHost.mask6_spec own.length)
      simp only [hlt, ↓reduceIte, lift, hm, fictionet_core.addresses.Address.v6, Std.bind_ok]
      exact ⟨_, rfl⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨none, rfl⟩

theorem is_group_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_group a = ok r := by
  unfold kinds.is_group
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have hsh : ∃ i1, arr.val[0] >>> 4#i32 = ok i1 := by
      have hspec : (arr.val[0] >>> 4#i32) ⦃ fun _ => True ⦄ := by
        step
      exact ok_of_wp hspec
    obtain ⟨i1, hi1⟩ := hsh
    simp only [h0, hi1, lift, Std.bind_ok]
    exact ⟨_, rfl⟩
  | V6 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    simp only [h0, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem may_hold_ok (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6) :
    ∃ r, kinds.may_hold addrs4 addrs6 = ok r := by
  unfold kinds.may_hold
  obtain ⟨r, hr, _⟩ := IpLayerTop.addrs_valid_answers _ addrs4 addrs6
  exact ⟨r, hr⟩

theorem is_unicast_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_unicast a = ok r := by
  unfold kinds.is_unicast
  cases a with
  | V4 arr =>
    simp only [lift, Std.bind_ok]
    exact ok_of_wp (IpLayerRoutes.is_unicast4_spec (core.num.U32.from_be_bytes arr))
  | V6 arr =>
    simp only [lift, Std.bind_ok]
    exact may_hold_ok _ _

theorem is_group_of_link_ok (a : fictionet_core.addresses.Address) :
    ∃ r, kinds.is_group_of_link a = ok r := by
  unfold kinds.is_group_of_link
  cases a with
  | V4 arr =>
    have h0 : Array.index_usize arr 0#usize = ok arr.val[0] := by simp [Array.index_usize, arr.property]
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    have h2 : Array.index_usize arr 2#usize = ok arr.val[2] := by simp [Array.index_usize, arr.property]
    simp only [h0, h1, h2, Std.bind_ok]
    exact ⟨_, rfl⟩
  | V6 arr =>
    have h1 : Array.index_usize arr 1#usize = ok arr.val[1] := by simp [Array.index_usize, arr.property]
    simp only [h1, lift, Std.bind_ok]
    exact ⟨_, rfl⟩

end RouterProofs.Effect.Kinds
