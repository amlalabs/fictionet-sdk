import FictionetRouter.Groups.flows_addresses
import Ipv6Write
import IcmpHeaderRfc
import RouterProofs.Effect.Common
import RouterProofs.Effect.Flows.Basic
import Library

/-! # Effect of `flows::addresses`

`flows::addresses` returns the source and destination IP addresses of `p`
without error for every slice, returning IPv6 addresses when `ipv6::fixed`
succeeds and IPv4 addresses otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

theorem addresses_spec (p : Slice U8) :
    flows.addresses p ⦃ res =>
      SameFamily res.1 res.2 ∧
      (IsV6 res.1 ↔ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6)) ∧
      (IsV4 res.1 ↔ ¬ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6)) ⦄ := by
  unfold flows.addresses
  step with Ipv6Write.ipv6_fixed_read Effect.Common.defaultV6Cfg p as ⟨o, ho⟩
  cases o with
  | none =>
    try dsimp only
    have hnotv6 : ¬ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6) := by
      intro ⟨h40, hv6⟩
      rcases ho with ⟨hlt, _⟩ | ⟨_, herr⟩
      · simp only [List.length_map] at hlt
        change p.length < 40 at hlt
        omega
      · have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
        simp only [FictionetSpec.Ip.Ipv6HasError, FictionetSpec.Ip.v6Version, ← hb0] at herr
        exact herr.2 hv6
    by_cases hlt : Slice.len p < 20#usize
    · simp only [hlt, ↓reduceIte]
      have hv4 : ∃ a, fictionet_core.addresses.Address.v4 0#u32 = ok a ∧ IsV4 a := by
        unfold fictionet_core.addresses.Address.v4
        simp only [lift, bind_ok]
        exact ⟨_, rfl, ⟨_, rfl⟩⟩
      obtain ⟨a, ha, his4⟩ := hv4
      rw [ha, bind_ok, WP.spec_ok]
      obtain ⟨x, hx⟩ := his4
      refine ⟨Or.inl ⟨x, x, hx, hx⟩, ?_, ?_⟩
      · constructor
        · rintro ⟨_, hc⟩; rw [hx] at hc; cases hc
        · intro h; exact absurd h hnotv6
      · exact ⟨fun _ => hnotv6, fun _ => ⟨x, hx⟩⟩
    · simp only [hlt, ↓reduceIte]
      have h20 : 20 ≤ p.length := by scalar_tac
      step as ⟨i1, _⟩
      step as ⟨i2, _⟩
      step as ⟨i3, _⟩
      step as ⟨i4, _⟩
      step as ⟨i5, _⟩
      step as ⟨i6, _⟩
      step as ⟨i7, _⟩
      step as ⟨i8, _⟩
      refine ⟨Or.inl ⟨_, _, rfl, rfl⟩, ?_, ?_⟩
      · constructor
        · rintro ⟨_, hc⟩; cases hc
        · intro h; exact absurd h hnotv6
      · exact ⟨fun _ => hnotv6, fun _ => ⟨_, rfl⟩⟩
  | some fixed =>
    try dsimp only
    have hv6 : 40 ≤ p.length ∧ p.val[0]!.val / 16 = 6 := by
      obtain ⟨h40, hv, _⟩ := ho
      have h40' : 40 ≤ p.length := by simpa only [List.length_map] using h40
      have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
      have hv' : p.val[0]!.val / 16 = 6 := by
        unfold FictionetSpec.Ip.v6Version at hv
        rw [← hb0] at hv
        exact hv
      exact ⟨h40', hv'⟩
    have ha : ∃ a, fictionet_core.addresses.Address.v6 fixed.source = ok a ∧ IsV6 a := by
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, bind_ok]
      exact ⟨_, rfl, ⟨_, rfl⟩⟩
    have ha1 : ∃ a, fictionet_core.addresses.Address.v6 fixed.destination = ok a ∧ IsV6 a := by
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, bind_ok]
      exact ⟨_, rfl, ⟨_, rfl⟩⟩
    obtain ⟨a, hfa, x, hx⟩ := ha
    obtain ⟨a1, hfa1, y, hy⟩ := ha1
    rw [hfa, bind_ok, hfa1, bind_ok, WP.spec_ok]
    refine ⟨Or.inr ⟨x, y, hx, hy⟩, ?_, ?_⟩
    · exact ⟨fun _ => hv6, fun _ => ⟨x, hx⟩⟩
    · constructor
      · rintro ⟨_, hc⟩; rw [hx] at hc; cases hc
      · intro hn; exact absurd hv6 hn

theorem addresses_ok (p : Slice U8) :
    ∃ res, flows.addresses p = ok res := by
  obtain ⟨res, hres, _⟩ := Library.ok_of_spec (addresses_spec p)
  exact ⟨res, hres⟩

end RouterProofs.Flows
