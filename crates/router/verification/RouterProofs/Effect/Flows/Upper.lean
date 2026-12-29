import FictionetRouter.Groups.flows_upper
import FictionetRouter.Groups.rules_Refusal
import IcmpEncoder.Helpers
import Ipv6Write
import Ipv6Upper
import Ipv6Walk
import RouterProofs.Effect.Common
import RouterProofs.Effect.Flows.AfterFragment
import Library

/-! # Effects of `flows::upper` and `flows::protocol`

`flows::upper` and `flows::protocol` return without error for every byte slice.
Whenever `flows::upper` returns `Upper.Here protocol at`, the slice is either
an IPv4 header of length `20 ≤ at ≤ p.length` or an IPv6 packet with
`40 ≤ at ≤ p.length`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

/-- Contract of `header::ipv4_header_len` on non-empty slices. -/
def HeaderLenSpec : Prop :=
  ∀ (p : Slice U8), 0 < p.length →
    ∃ hl, header.ipv4_header_len p = ok hl ∧ hl.val = (p.val[0]!.val % 16) * 4

/-- Well-formedness of an `Upper` classification relative to `p`. -/
def UpperValid (p : Slice U8) : flows.Upper → Prop
  | .Here _ at_ =>
      (20 ≤ p.length ∧ 20 ≤ at_.val ∧ at_.val ≤ p.length ∧ p.val[0]!.val / 16 = 4) ∨
      (40 ≤ p.length ∧ 40 ≤ at_.val ∧ at_.val ≤ p.length ∧ p.val[0]!.val / 16 = 6)
  | .Elsewhere _ =>
      (20 ≤ p.length ∧ p.val[0]!.val / 16 = 4) ∨
      (40 ≤ p.length ∧ p.val[0]!.val / 16 = 6)
  | .Hidden => True

private theorem quotedUpperBy_bounds (skipAh : Bool) :
    ∀ (fuel : Nat) (B : FictionetSpec.Ip.Bytes) (next at_ pr pos : Nat),
      at_ ≤ B.length →
      FictionetSpec.Ip.Host.quotedUpperBy skipAh fuel B next at_ = some (pr, pos) →
      at_ ≤ pos ∧ pos ≤ B.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro B next at_ pr pos _ h
    simp [FictionetSpec.Ip.Host.quotedUpperBy] at h
  | succ fuel ih =>
    intro B next at_ pr pos hle h
    unfold FictionetSpec.Ip.Host.quotedUpperBy at h
    split at h
    · split at h
      · dsimp only at h
        generalize (if next = 51 then 4 * (FictionetSpec.Ip.byteAt B (at_ + 1) + 2)
          else 8 * (FictionetSpec.Ip.byteAt B (at_ + 1) + 1)) = n at h
        split at h
        · cases h
        · split at h
          · rename_i _ _ _ hfit
            have ⟨h1, h2⟩ := ih B _ _ pr pos hfit h
            omega
          · cases h
      · cases h
    · split at h
      · split at h
        · rename_i _ hfit
          have ⟨h1, h2⟩ := ih B _ _ pr pos (by omega) h
          omega
        · cases h
      · split at h
        · cases h
        · simp at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨Nat.le_refl _, hle⟩

theorem upper_spec (hlen : HeaderLenSpec) (p : Slice U8) :
    flows.upper p ⦃ u => UpperValid p u ⦄ := by
  unfold flows.upper
  step with IcmpEncoder.valid_v4_quote_spec p as ⟨b, hb⟩
  by_cases hv4 : b = true
  · simp only [hv4, ↓reduceIte]
    have ⟨h20w, hverw, hihlw, hfitw⟩ := hb.mp hv4
    have h20 : 20 ≤ p.length := by simpa only [List.length_map] using h20w
    have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
    have hver4 : p.val[0]!.val / 16 = 4 := by
      unfold FictionetSpec.Ip.v4Version at hverw
      rw [← hb0] at hverw
      exact hverw
    step as ⟨pr, _⟩
    step as ⟨i, _⟩
    step as ⟨i1, _⟩
    simp only [lift, bind_ok]
    set i2 := core.num.U16.from_be_bytes (Array.make 2#usize [i, i1])
    set i3 := i2 &&& 8191#u16
    by_cases hfrag : i3 != 0#u16
    · simp only [hfrag, ↓reduceIte, WP.spec_ok]
      exact Or.inl ⟨h20, hver4⟩
    · simp only [hfrag, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hl, hhl, hhlv⟩ := hlen p (by omega)
      rw [hhl, bind_ok, WP.spec_ok]
      have hihl_eq : p.val[0]!.val % 16 = FictionetSpec.Ip.v4Ihl
          (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) p.val) := by
        unfold FictionetSpec.Ip.v4Ihl
        rw [← hb0]
      have hlen_eq : FictionetSpec.Ip.v4HeaderLen
          (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) p.val) = hl.val := by
        unfold FictionetSpec.Ip.v4HeaderLen; omega
      have hfit : hl.val ≤ p.length := by
        have : (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) p.val).length = p.length := by
          simp only [List.length_map]
        omega
      exact Or.inl ⟨h20, by omega, hfit, hver4⟩
  · simp only [hv4, Bool.false_eq_true, ↓reduceIte]
    step with Ipv6Write.ipv6_fixed_read Effect.Common.defaultV6Cfg p as ⟨o, ho⟩
    cases o with
    | none =>
      try dsimp only
      simp only [WP.spec_ok]; trivial
    | some fixed =>
      try dsimp only
      obtain ⟨h40w, hv6w, _⟩ := ho
      have h40 : 40 ≤ p.length := by simpa only [List.length_map] using h40w
      have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
      have hv6 : p.val[0]!.val / 16 = 6 := by
        unfold FictionetSpec.Ip.v6Version at hv6w
        rw [← hb0] at hv6w
        exact hv6w
      have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := ProtoIp.ipv6_HEADER_eq
      rw [hh]
      step with Ipv6Upper.ipv6_upper_skipping_ah p fixed.next_header 40#usize (p.length + 1) (by omega) as ⟨o1, ho1⟩
      cases o1 with
      | some p1 =>
        rcases p1 with ⟨pr, pos⟩
        have ⟨hge, hle⟩ := quotedUpperBy_bounds true (p.length + 1) _ fixed.next_header.val 40 pr.val pos.val
          h40w ho1.symm
        change (ok (flows.Upper.Here pr pos)) ⦃ fun u => UpperValid p u ⦄
        rw [WP.spec_ok]
        exact Or.inr ⟨h40, hge, by simpa only [List.length_map] using hle, hv6⟩
      | none =>
        try dsimp only
        obtain ⟨r, hr_eq, hr⟩ := Library.ok_of_spec
          (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
        rw [hr_eq, bind_ok]
        cases r with
        | Err _ =>
          try dsimp only
          simp only [WP.spec_ok]; trivial
        | Ok pkt =>
          try dsimp only
          cases ht : pkt.tail with
          | Upper _ _ =>
            try dsimp only; simp only [WP.spec_ok]; trivial
          | Ipsec pr _ =>
            try dsimp only
            split
            · simp only [WP.spec_ok]; exact Or.inr ⟨h40, hv6⟩
            · simp only [WP.spec_ok]; trivial
          | NoNext _ =>
            try dsimp only; simp only [WP.spec_ok]
            exact Or.inr ⟨h40, hv6⟩
          | Fragment at_ =>
            try dsimp only
            have hat_lt : at_.val < p.length := by
              have hshows := Ipv6Walk.decode_shows Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p hr_eq
              obtain ⟨bd, _, hbd_le, hrest1⟩ := hshows.bounds
              obtain ⟨_, _, hrest2⟩ := hrest1
              obtain ⟨_, _, hwalk⟩ := hrest2
              obtain ⟨_, _, b, _, _, _, hstep⟩ := hwalk
              rw [ht] at hstep
              obtain ⟨_, whole⟩ := hstep
              have hb := whole.at_eq
              have hf := whole.header_fits
              subst hb
              omega
            step as ⟨nx, _⟩
            apply WP.spec_mono (after_fragment_spec nx)
            intro u hu
            rcases hu with rfl | rfl
            · exact Or.inr ⟨h40, hv6⟩
            · trivial

theorem upper_ok (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ u, flows.upper p = ok u ∧ UpperValid p u :=
  Library.ok_of_spec (upper_spec hlen p)

theorem protocol_spec (hlen : HeaderLenSpec) (p : Slice U8) :
    flows.protocol p ⦃ r =>
      ∀ pr, r = .Ok pr → ∃ u, flows.upper p = ok u ∧ u ≠ .Hidden ⦄ := by
  unfold flows.protocol
  obtain ⟨u, hu, _⟩ := upper_ok hlen p
  rw [hu, bind_ok]
  cases u with
  | Here pr _ =>
    dsimp only
    have hip : ∃ ip, core.convert.IntoFrom.into
        fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8 pr = ok ip := by
      unfold core.convert.IntoFrom.into fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8
        fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8.from
      dsimp only
      split <;> exact ⟨_, rfl⟩
    obtain ⟨ip, hip⟩ := hip
    rw [hip, bind_ok, WP.spec_ok]
    intro _ _; exact ⟨_, rfl, by simp⟩
  | Elsewhere pr =>
    dsimp only
    have hip : ∃ ip, core.convert.IntoFrom.into
        fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8 pr = ok ip := by
      unfold core.convert.IntoFrom.into fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8
        fictionet_net.address.IpProtocol.Insts.CoreConvertFromU8.from
      dsimp only
      split <;> exact ⟨_, rfl⟩
    obtain ⟨ip, hip⟩ := hip
    rw [hip, bind_ok, WP.spec_ok]
    intro _ _; exact ⟨_, rfl, by simp⟩
  | Hidden =>
    rw [WP.spec_ok]
    intro _ h; cases h

theorem protocol_ok (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ r, flows.protocol p = ok r := by
  obtain ⟨r, hr, _⟩ := Library.ok_of_spec (protocol_spec hlen p)
  exact ⟨r, hr⟩

end RouterProofs.Flows
