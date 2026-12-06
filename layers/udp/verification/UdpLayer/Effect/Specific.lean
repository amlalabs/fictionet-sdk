import FictionetLayerUdp.Groups.specific
import Library

/-! # `specific`, the one place proofs read it

`specific destination d` chooses the specific destination address of an
arriving datagram: `some destination` when `d.specific` is `Destination` or
for IPv6 or non-group/non-broadcast IPv4, `some (.V4 a)` for `Own4 a` on an
IPv4 group/broadcast datagram, and `none` for `Unknown` or `Acquiring` on an
IPv4 group/broadcast datagram.

`specific_effect` states its run as `SpecificRun`, summing the call step with
`group4` when evaluated. This is the only file that unfolds `specific`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- The specific address selected for a broadcast/multicast IPv4 datagram. -/
def specificGroupAddr (sp : fictionet_interface_datagrams.Specific)
    (destination : fictionet_core.addresses.Address) : Option fictionet_core.addresses.Address :=
  match sp with
  | .Destination => some destination
  | .Own4 a => some (.V4 a)
  | .Unknown => none
  | .Acquiring => none

/-- What a run of `specific` answers and the steps it takes. -/
inductive SpecificRun : fictionet_core.addresses.Address →
    fictionet_interface_datagrams.Datagram (Slice U8) →
    Option fictionet_core.addresses.Address → Nat → Prop
  /-- `d.specific = Destination`: returns `some destination` directly. -/
  | direct {destination : fictionet_core.addresses.Address}
      {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      (is_dest : d.specific = .Destination) :
      SpecificRun destination d (some destination) 1
  /-- Non-`Destination` on IPv6: returns `some destination`. -/
  | v6 {dst : Std.Array U8 16#usize}
      {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      (not_dest : d.specific ≠ .Destination) :
      SpecificRun (.V6 dst) d (some (.V6 dst)) 1
  /-- Non-`Destination` on IPv4: runs `group4` and checks `grp || d.directed_broadcast`. -/
  | v4 {dst : Std.Array U8 4#usize}
      {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool}
      (not_dest : d.specific ≠ .Destination)
      (group : group4 (core.num.U32.from_be_bytes dst) = ok grp) :
      SpecificRun (.V4 dst) d
        (if grp || d.directed_broadcast then specificGroupAddr d.specific (.V4 dst)
         else some (.V4 dst)) (1 + 1)

/-- Every run of `specific` produces the same address option and step count. -/
theorem SpecificRun.det {destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {o1 o2 : Option fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : SpecificRun destination d o1 s1) (r2 : SpecificRun destination d o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .direct (is_dest := h1) =>
    match r2 with
    | .direct .. => exact ⟨rfl, rfl⟩
    | .v6 (not_dest := h2) | .v4 (not_dest := h2) .. => exact absurd h1 h2
  | .v6 (not_dest := h1) =>
    match r2 with
    | .direct (is_dest := h2) => exact absurd h2 h1
    | .v6 .. => exact ⟨rfl, rfl⟩
  | .v4 (not_dest := h1) (group := hg1) =>
    match r2 with
    | .direct (is_dest := h2) => exact absurd h2 h1
    | .v4 (group := hg2) .. =>
      rw [hg1, Result.ok.injEq] at hg2; subst hg2
      exact ⟨rfl, rfl⟩

/-- Exact step count of `specific` on `destination` and `d`. -/
def specificSteps (destination : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Nat :=
  match d.specific, destination with
  | .Destination, _ => 1
  | _, .V6 _ => 1
  | _, .V4 _ => 1 + 1

private theorem specific_v4_to_run {dst : Std.Array U8 4#usize}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out val : Option fictionet_core.addresses.Address}
    (hne : d.specific ≠ .Destination)
    (hval : val = specificGroupAddr d.specific (.V4 dst))
    (h : (do
      let i ← lift (core.num.U32.from_be_bytes dst)
      let b1 ← group4 i
      if b1 || d.directed_broadcast then ok val
      else ok (some (.V4 dst))) = ok out) :
    SpecificRun (.V4 dst) d out (1 + 1) := by
  simp only [lift, bind_ok] at h
  obtain ⟨grp, hg, h1⟩ := Library.bind_ok_inv h
  cases hgb : grp || d.directed_broadcast with
  | true =>
    simp only [hgb, ↓reduceIte, Result.ok.injEq] at h1
    rw [hval] at h1
    subst h1
    simpa only [hgb, ↓reduceIte] using SpecificRun.v4 hne hg
  | false =>
    simp only [hgb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    simpa only [hgb, Bool.false_eq_true, ↓reduceIte] using SpecificRun.v4 hne hg

theorem specific_to_run {destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : Option fictionet_core.addresses.Address}
    (h : specific destination d = ok out) :
    SpecificRun destination d out (specificSteps destination d) := by
  unfold specific at h
  cases hsp : d.specific with
  | Destination =>
    simp only [hsp, bind_ok, uncurry_apply_pair, ↓reduceIte, Result.ok.injEq] at h
    subst h
    simp only [specificSteps, hsp]
    exact .direct hsp
  | Own4 a =>
    simp only [hsp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    have hne : d.specific ≠ .Destination := by intro e; rw [hsp] at e; cases e
    cases destination with
    | V6 dst =>
      have hout := Result.ok.injEq.mp h
      subst hout
      simp only [specificSteps, hsp]
      exact .v6 hne
    | V4 dst =>
      simp only [specificSteps, hsp]
      exact specific_v4_to_run hne (by rw [hsp]; rfl) h
  | Unknown =>
    simp only [hsp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    have hne : d.specific ≠ .Destination := by intro e; rw [hsp] at e; cases e
    cases destination with
    | V6 dst =>
      have hout := Result.ok.injEq.mp h
      subst hout
      simp only [specificSteps, hsp]
      exact .v6 hne
    | V4 dst =>
      simp only [specificSteps, hsp]
      exact specific_v4_to_run hne (by rw [hsp]; rfl) h
  | Acquiring =>
    simp only [hsp, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    have hne : d.specific ≠ .Destination := by intro e; rw [hsp] at e; cases e
    cases destination with
    | V6 dst =>
      have hout := Result.ok.injEq.mp h
      subst hout
      simp only [specificSteps, hsp]
      exact .v6 hne
    | V4 dst =>
      simp only [specificSteps, hsp]
      exact specific_v4_to_run hne (by rw [hsp]; rfl) h

theorem specific_of_run {destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : Option fictionet_core.addresses.Address} {steps : Nat}
    (run : SpecificRun destination d out steps) :
    specific destination d = ok out := by
  unfold specific
  match run with
  | .direct (is_dest := hdest) =>
    simp only [hdest, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | .v6 (not_dest := hne) =>
    cases hsp : d.specific with
    | Destination => exact absurd hsp hne
    | Own4 _ | Unknown | Acquiring =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .v4 (not_dest := hne) (group := hg) =>
    cases hsp : d.specific with
    | Destination => exact absurd hsp hne
    | Own4 a =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
      rw [hg, bind_ok]
      cases hgb : _ || d.directed_broadcast <;> simp [specificGroupAddr]
    | Unknown =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
      rw [hg, bind_ok]
      cases hgb : _ || d.directed_broadcast <;> simp [specificGroupAddr]
    | Acquiring =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
      rw [hg, bind_ok]
      cases hgb : _ || d.directed_broadcast <;> simp [specificGroupAddr]

/-- `specific` returns `out` if and only if a `SpecificRun` yields `out`. -/
theorem specific_effect (destination : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (out : Option fictionet_core.addresses.Address) :
    specific destination d = ok out ↔
      SpecificRun destination d out (specificSteps destination d) :=
  ⟨specific_to_run, specific_of_run⟩

end UdpEffect
