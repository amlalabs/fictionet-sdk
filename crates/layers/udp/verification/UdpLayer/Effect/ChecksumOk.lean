import FictionetLayerUdp.Groups.checksum_ok
import Library

/-! # `checksum_ok`, the one place proofs read it

`checksum_ok source destination octets` reads the 16-bit checksum field at
octets 6 and 7. When the field is zero, it accepts IPv4 and rejects IPv6.
Otherwise it pairs the addresses via `udp_addresses` and calls
`datagram::verify`.

`checksum_ok_effect` states its run as `ChecksumOkRun`, with the checksum field
read as `ChecksumOkField`. This is the only file that unfolds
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

/-- What a run of `checksum_ok` answers. -/
inductive ChecksumOkRun (source : fictionet_core.addresses.Address) :
    fictionet_core.addresses.Address → Slice U8 → Bool → Prop
  /-- Zero checksum field on IPv4: accepted. -/
  | zero_v4 {dst : Std.Array U8 4#usize} {octets : Slice U8}
      (field_run : ChecksumOkField octets 0#u16) :
      ChecksumOkRun source (.V4 dst) octets true
  /-- Zero checksum field on IPv6: rejected. -/
  | zero_v6 {dst : Std.Array U8 16#usize} {octets : Slice U8}
      (field_run : ChecksumOkField octets 0#u16) :
      ChecksumOkRun source (.V6 dst) octets false
  /-- Nonzero checksum field with mismatched address families: rejected. -/
  | mismatch {destination : fictionet_core.addresses.Address} {octets : Slice U8}
      {field : U16}
      (field_run : ChecksumOkField octets field)
      (nonzero : field ≠ 0#u16)
      (addrs : udp_addresses source destination = ok none) :
      ChecksumOkRun source destination octets false
  /-- Nonzero checksum field with matching address families: delegates to `datagram::verify`. -/
  | verified {destination : fictionet_core.addresses.Address} {octets : Slice U8}
      {field : U16} {addrs_val : fictionet_proto_udp.datagram.Addresses}
      {res : Bool}
      (field_run : ChecksumOkField octets field)
      (nonzero : field ≠ 0#u16)
      (addrs : udp_addresses source destination = ok (some addrs_val))
      (verify : fictionet_proto_udp.datagram.verify addrs_val octets = ok res) :
      ChecksumOkRun source destination octets res

theorem checksum_ok_to_run {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {out : Bool}
    (h : checksum_ok source destination octets = ok out) :
    ChecksumOkRun source destination octets out := by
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
    {octets : Slice U8} {out : Bool}
    (run : ChecksumOkRun source destination octets out) :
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
      ChecksumOkRun source destination octets out :=
  ⟨checksum_ok_to_run, checksum_ok_of_run⟩

end UdpEffect
