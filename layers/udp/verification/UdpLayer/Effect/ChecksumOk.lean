import FictionetLayerUdp.Groups.checksum_ok
import Library

/-! # `checksum_ok`, the one place proofs read it

`checksum_ok source destination octets` reads the 16-bit checksum field at
octets 6 and 7. When the field is zero, it accepts IPv4 and rejects IPv6.
Otherwise it pairs the addresses via `udp_addresses` and calls
`datagram::verify`.

`checksum_ok_effect` states its run as `ChecksumOkRun`, carrying the step count
of the call plus `udp_addresses` when taken. This is the only file that unfolds
`checksum_ok`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Reading the 16-bit checksum field at octets 6 and 7 of `octets`. -/
inductive ChecksumOkField (octets : Slice U8) : U16 → Prop
  | mk {hi lo : U8} {shifted : U16}
      (hi_byte : Slice.index_usize octets 6#usize = ok hi)
      (hi_shift : core.convert.num.FromU16U8.from hi <<< 8#i32 = ok shifted)
      (lo_byte : Slice.index_usize octets 7#usize = ok lo) :
      ChecksumOkField octets (shifted ||| core.convert.num.FromU16U8.from lo)

/-- What a run of `checksum_ok` answers and the steps it takes. -/
inductive ChecksumOkRun (source : fictionet_core.addresses.Address) :
    fictionet_core.addresses.Address → Slice U8 → Bool → Nat → Prop
  /-- Zero checksum field on IPv4: accepted. -/
  | zero_v4 {dst : Std.Array U8 4#usize} {octets : Slice U8}
      (field_run : ChecksumOkField octets 0#u16) :
      ChecksumOkRun source (.V4 dst) octets true 1
  /-- Zero checksum field on IPv6: rejected. -/
  | zero_v6 {dst : Std.Array U8 16#usize} {octets : Slice U8}
      (field_run : ChecksumOkField octets 0#u16) :
      ChecksumOkRun source (.V6 dst) octets false 1
  /-- Nonzero checksum field with mismatched address families: rejected. -/
  | mismatch {destination : fictionet_core.addresses.Address} {octets : Slice U8}
      {field : U16}
      (field_run : ChecksumOkField octets field)
      (nonzero : field ≠ 0#u16)
      (addrs : udp_addresses source destination = ok none) :
      ChecksumOkRun source destination octets false (1 + 1)
  /-- Nonzero checksum field with matching address families: delegates to `datagram::verify`. -/
  | verified {destination : fictionet_core.addresses.Address} {octets : Slice U8}
      {field : U16} {addrs_val : fictionet_proto_udp.datagram.Addresses}
      {res : Bool}
      (field_run : ChecksumOkField octets field)
      (nonzero : field ≠ 0#u16)
      (addrs : udp_addresses source destination = ok (some addrs_val))
      (verify : fictionet_proto_udp.datagram.verify addrs_val octets = ok res) :
      ChecksumOkRun source destination octets res (1 + 1)

private theorem checksum_field_det {octets : Slice U8} {f1 f2 : U16}
    (r1 : ChecksumOkField octets f1) (r2 : ChecksumOkField octets f2) : f1 = f2 := by
  match r1 with
  | .mk (hi_byte := h1a) (hi_shift := hs1) (lo_byte := h2a) =>
    match r2 with
    | .mk (hi_byte := h1b) (hi_shift := hs2) (lo_byte := h2b) =>
      rw [h1a, Result.ok.injEq] at h1b; subst h1b
      rw [hs1, Result.ok.injEq] at hs2; subst hs2
      rw [h2a, Result.ok.injEq] at h2b; subst h2b
      rfl

/-- Every run of `checksum_ok` produces the same boolean and step count. -/
theorem ChecksumOkRun.det {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : ChecksumOkRun source destination octets b1 s1)
    (r2 : ChecksumOkRun source destination octets b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .zero_v4 (field_run := hf1) =>
    match r2 with
    | .zero_v4 .. => exact ⟨rfl, rfl⟩
    | .mismatch (field_run := hf2) (nonzero := hne2) .. | .verified (field_run := hf2) (nonzero := hne2) .. =>
      exact absurd (checksum_field_det hf1 hf2).symm hne2
  | .zero_v6 (field_run := hf1) =>
    match r2 with
    | .zero_v6 .. => exact ⟨rfl, rfl⟩
    | .mismatch (field_run := hf2) (nonzero := hne2) .. | .verified (field_run := hf2) (nonzero := hne2) .. =>
      exact absurd (checksum_field_det hf1 hf2).symm hne2
  | .mismatch (field_run := hf1) (nonzero := hne1) (addrs := ha1) =>
    match r2 with
    | .zero_v4 (field_run := hf2) | .zero_v6 (field_run := hf2) => exact absurd (checksum_field_det hf1 hf2) hne1
    | .mismatch .. => exact ⟨rfl, rfl⟩
    | .verified (addrs := ha2) .. =>
      rw [ha1, Result.ok.injEq] at ha2
      cases ha2
  | .verified (field_run := hf1) (nonzero := hne1) (addrs := ha1) (verify := hv1) =>
    match r2 with
    | .zero_v4 (field_run := hf2) | .zero_v6 (field_run := hf2) => exact absurd (checksum_field_det hf1 hf2) hne1
    | .mismatch (addrs := ha2) .. =>
      rw [ha1, Result.ok.injEq] at ha2
      cases ha2
    | .verified (addrs := ha2) (verify := hv2) .. =>
      rw [ha1, Result.ok.injEq, Option.some.injEq] at ha2
      subst ha2
      rw [hv1, Result.ok.injEq] at hv2
      exact ⟨hv2, rfl⟩

/-- Exact step count of `checksum_ok` on `octets`. -/
noncomputable def checksumOkSteps (octets : Slice U8) : Nat :=
  open Classical in
  if ChecksumOkField octets 0#u16 then 1 else 1 + 1

theorem checksum_ok_to_run {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {out : Bool}
    (h : checksum_ok source destination octets = ok out) :
    ChecksumOkRun source destination octets out (checksumOkSteps octets) := by
  unfold checksum_ok at h
  obtain ⟨hi, hhi, h1⟩ := Library.bind_ok_inv h
  dsimp only [lift] at h1
  rw [bind_ok] at h1
  obtain ⟨shifted, hsh, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨lo, hlo, h3⟩ := Library.bind_ok_inv h2
  rw [bind_ok, bind_ok] at h3
  set field := shifted ||| core.convert.num.FromU16U8.from lo with hfield_def
  by_cases hf0 : field = 0#u16
  · simp only [hf0, ↓reduceIte] at h3
    have hfr : ChecksumOkField octets 0#u16 := by
      rw [← hf0, hfield_def]
      exact .mk hhi hsh hlo
    have hst : checksumOkSteps octets = 1 := by
      simp only [checksumOkSteps, hfr, ↓reduceIte]
    rw [hst]
    cases destination with
    | V4 dst =>
      have hout := Result.ok.injEq.mp h3
      subst hout
      exact .zero_v4 hfr
    | V6 dst =>
      have hout := Result.ok.injEq.mp h3
      subst hout
      exact .zero_v6 hfr
  · simp only [hf0, ↓reduceIte] at h3
    have hfr : ChecksumOkField octets field := by
      rw [hfield_def]
      exact .mk hhi hsh hlo
    have hne : ¬ ChecksumOkField octets 0#u16 := fun h0 => hf0 (checksum_field_det hfr h0)
    have hst : checksumOkSteps octets = 1 + 1 := by
      simp only [checksumOkSteps, hne, ↓reduceIte]
    rw [hst]
    obtain ⟨oaddr, haddr, h4⟩ := Library.bind_ok_inv h3
    cases oaddr with
    | none =>
      have hout := Result.ok.injEq.mp h4
      subst hout
      exact .mismatch (.mk hhi hsh hlo) hf0 haddr
    | some addrs_val =>
      exact .verified (.mk hhi hsh hlo) hf0 haddr h4

private theorem checksum_field_eval {octets : Slice U8} {field : U16} {α : Type}
    {f : U16 → Result α} (h : ChecksumOkField octets field) :
    (do
      let i ← Slice.index_usize octets 6#usize
      let i1 ← lift (core.convert.num.FromU16U8.from i)
      let i2 ← i1 <<< 8#i32
      let i3 ← Slice.index_usize octets 7#usize
      let i4 ← lift (core.convert.num.FromU16U8.from i3)
      let fld ← lift (i2 ||| i4)
      f fld) = f field := by
  match h with
  | .mk (hi_byte := hhi) (hi_shift := hsh) (lo_byte := hlo) =>
    rw [hhi, bind_ok]
    simp only [lift, bind_ok]
    rw [hsh, bind_ok, hlo, bind_ok]

theorem checksum_ok_of_run {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {out : Bool} {steps : Nat}
    (run : ChecksumOkRun source destination octets out steps) :
    checksum_ok source destination octets = ok out := by
  unfold checksum_ok
  match run with
  | .zero_v4 (field_run := hfield) =>
    refine Eq.trans (checksum_field_eval hfield) ?_
    simp only [↓reduceIte]
  | .zero_v6 (field_run := hfield) =>
    refine Eq.trans (checksum_field_eval hfield) ?_
    simp only [↓reduceIte]
  | .mismatch (field_run := hfield) (nonzero := hne) (addrs := haddr) =>
    refine Eq.trans (checksum_field_eval hfield) ?_
    simp only [hne, ↓reduceIte]
    rw [haddr, bind_ok]
  | .verified (field_run := hfield) (nonzero := hne) (addrs := haddr) (verify := hver) =>
    refine Eq.trans (checksum_field_eval hfield) ?_
    simp only [hne, ↓reduceIte]
    rw [haddr, bind_ok]
    exact hver

/-- `checksum_ok` returns `out` if and only if a `ChecksumOkRun` yields `out`. -/
theorem checksum_ok_effect (source destination : fictionet_core.addresses.Address)
    (octets : Slice U8) (out : Bool) :
    checksum_ok source destination octets = ok out ↔
      ChecksumOkRun source destination octets out (checksumOkSteps octets) :=
  ⟨checksum_ok_to_run, checksum_ok_of_run⟩

end UdpEffect
