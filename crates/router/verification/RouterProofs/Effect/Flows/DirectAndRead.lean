import FictionetRouter.Groups.flows_direct
import FictionetRouter.Groups.flows_read
import FictionetRouter.Groups.flows_addresses_with
import RouterProofs.Effect.Flows.Addresses
import RouterProofs.Effect.Flows.Speaker
import Library

/-! # Effects of `flows::direct`, `flows::read`, and `flows::addresses_with`

`flows::direct` returns without error under `UpperValid`, and `flows::read`
and `flows::addresses_with` return without error for every slice `p`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

theorem direct_spec (hlen : HeaderLenSpec) (p : Slice U8) (upper : flows.Upper)
    (hup : UpperValid p upper) :
    flows.direct p upper ⦃ r =>
      match r with
      | .Ok (some flow) =>
          (IsV6 flow.source.address ↔ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6)) ∧
          (IsV4 flow.source.address ↔ ¬ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6))
      | _ => True ⦄ := by
  unfold flows.direct
  step with ports_of_spec p upper hup as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases opt with
    | none =>
      dsimp only; rw [WP.spec_ok]; trivial
    | some ports =>
      have hvalid : PortsValid p upper ports := hr
      obtain ⟨pr, at_, _, hpv⟩ := hvalid
      cases ports with
      | Both a =>
        dsimp only
        obtain ⟨_, h4⟩ := hpv
        obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_spec p a (by omega))
        obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
          (show (a + 2#usize) ⦃ r => r.val = a.val + 2 ⦄ by step as ⟨i1, hi1⟩; omega)
        obtain ⟨i2, hi2, _⟩ := Library.ok_of_spec (port_at_spec p i1 (by omega))
        simp only [hi, hi1, hi2, bind_ok, uncurry_apply_pair]
        obtain ⟨⟨from_, to_⟩, haddr_run, _, hv6, hv4⟩ := Library.ok_of_spec (addresses_spec p)
        dsimp only at hv6 hv4
        simp only [haddr_run, bind_ok, uncurry_apply_pair]
        step with protocol_spec hlen p as ⟨rp, _⟩
        cases rp with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, WP.spec_ok]
        | Ok proto =>
          simp only [fictionet_core.addresses.Endpoint.new, bind_ok, WP.spec_ok]
          exact ⟨hv6, hv4⟩
      | Source a =>
        dsimp only
        obtain ⟨_, h8⟩ := hpv
        obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_spec p a (by omega))
        simp only [hi, bind_ok, uncurry_apply_pair]
        obtain ⟨⟨from_, to_⟩, haddr_run, _, hv6, hv4⟩ := Library.ok_of_spec (addresses_spec p)
        dsimp only at hv6 hv4
        simp only [haddr_run, bind_ok, uncurry_apply_pair]
        step with protocol_spec hlen p as ⟨rp, _⟩
        cases rp with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, WP.spec_ok]
        | Ok proto =>
          simp only [fictionet_core.addresses.Endpoint.new, bind_ok, WP.spec_ok]
          exact ⟨hv6, hv4⟩
      | Destination a =>
        dsimp only
        obtain ⟨_, h8⟩ := hpv
        obtain ⟨i, hi, _⟩ := Library.ok_of_spec (port_at_spec p a (by omega))
        simp only [hi, bind_ok, uncurry_apply_pair]
        obtain ⟨⟨from_, to_⟩, haddr_run, _, hv6, hv4⟩ := Library.ok_of_spec (addresses_spec p)
        dsimp only at hv6 hv4
        simp only [haddr_run, bind_ok, uncurry_apply_pair]
        step with protocol_spec hlen p as ⟨rp, _⟩
        cases rp with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, WP.spec_ok]
        | Ok proto =>
          simp only [fictionet_core.addresses.Endpoint.new, bind_ok, WP.spec_ok]
          exact ⟨hv6, hv4⟩

theorem read_spec (hlen : HeaderLenSpec) (p : Slice U8) :
    flows.read p ⦃ _ => True ⦄ := by
  unfold flows.read
  obtain ⟨⟨at_, u⟩, hspk, hsp⟩ := speaker_ok hlen p
  simp only [hspk, bind_ok, uncurry_apply_pair]
  have hle := hsp.at_le
  step as ⟨s, hs, hslen⟩
  step with direct_spec hlen s u (hsp.said_valid s hs) as ⟨r, _⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases opt with
    | none => dsimp only; rw [WP.spec_ok]; trivial
    | some fl =>
      dsimp only
      obtain ⟨f, hf, _⟩ := as_said_ok at_ fl
      rw [hf, bind_ok, WP.spec_ok]; trivial

theorem read_ok (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ r, flows.read p = ok r := by
  obtain ⟨r, hr, _⟩ := Library.ok_of_spec (read_spec hlen p)
  exact ⟨r, hr⟩

theorem addresses_with_spec (hlen : HeaderLenSpec)
    (hsame : ∀ a b, ∃ r, kinds.same a b = ok r)
    (p : Slice U8) (changed : Option flows.Flow) :
    flows.addresses_with p changed ⦃ res =>
      (IsV6 res.1 ↔ (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6)) ∨
        ∃ fl, changed = some fl ∧ res.1 = fl.source.address ⦄ := by
  unfold flows.addresses_with
  obtain ⟨⟨from_, to_⟩, haddr_run, _, hv6, _⟩ := Library.ok_of_spec (addresses_spec p)
  dsimp only at hv6
  simp only [haddr_run, bind_ok, uncurry_apply_pair]
  step with read_spec hlen p as ⟨r⟩
  cases changed with
  | none =>
    dsimp only; rw [WP.spec_ok]; exact Or.inl hv6
  | some fl =>
    cases r with
    | Err _ => dsimp only; rw [WP.spec_ok]; exact Or.inl hv6
    | Ok opt =>
      cases opt with
      | none => dsimp only; rw [WP.spec_ok]; exact Or.inl hv6
      | some old =>
        dsimp only
        step with follow_spec from_ old.source fl.source hsame as ⟨a, ha⟩
        step with follow_spec to_ old.destination fl.destination hsame as ⟨a1, _⟩
        rcases ha with rfl | rfl
        · exact Or.inl hv6
        · exact Or.inr ⟨fl, rfl, rfl⟩

theorem addresses_with_ok (hlen : HeaderLenSpec)
    (hsame : ∀ a b, ∃ r, kinds.same a b = ok r)
    (p : Slice U8) (changed : Option flows.Flow) :
    ∃ res, flows.addresses_with p changed = ok res := by
  obtain ⟨res, hres, _⟩ := Library.ok_of_spec (addresses_with_spec hlen hsame p changed)
  exact ⟨res, hres⟩

end RouterProofs.Flows
