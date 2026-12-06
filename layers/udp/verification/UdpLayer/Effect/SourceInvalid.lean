import FictionetLayerUdp.Groups.source_invalid
import Library

/-! # `source_invalid`, the one place proofs read it

`source_invalid source d` tests whether `source` is an invalid datagram source
(multicast/broadcast, directed broadcast, or loopback arriving from outside).

`source_invalid_effect` states its run as `SourceInvalidRun`, summing the call
step with `group4` or `group6`. This is the only file that unfolds
`source_invalid`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `source_invalid` answers and the steps it takes. -/
inductive SourceInvalidRun : fictionet_core.addresses.Address →
    fictionet_interface_datagrams.Datagram (Slice U8) → Bool → Nat → Prop
  /-- IPv4 source: checks `group4`, directed broadcast, and outside loopback. -/
  | v4 {a : Std.Array U8 4#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool} {hi8 : U32}
      (group : group4 (core.num.U32.from_be_bytes a) = ok grp)
      (shift24 : core.num.U32.from_be_bytes a >>> 24#i32 = ok hi8) :
      SourceInvalidRun (.V4 a) d
        ((grp || d.source_directed_broadcast) || (d.from_outside && (hi8 = 127#u32))) (1 + 1)
  /-- IPv6 source: checks `group6` and outside loopback (`::1`). -/
  | v6 {a : Std.Array U8 16#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool}
      (group : group6 (core.num.U128.from_be_bytes a) = ok grp) :
      SourceInvalidRun (.V6 a) d
        (grp || (d.from_outside && (core.num.U128.from_be_bytes a = 1#u128))) (1 + 1)

/-- Every run of `source_invalid` produces the same boolean and step count. -/
theorem SourceInvalidRun.det {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : SourceInvalidRun source d b1 s1) (r2 : SourceInvalidRun source d b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .v4 (group := hga) (shift24 := h24a) =>
    match r2 with
    | .v4 (group := hgb) (shift24 := h24b) =>
      rw [hga, Result.ok.injEq] at hgb; subst hgb
      rw [h24a, Result.ok.injEq] at h24b; subst h24b
      exact ⟨rfl, rfl⟩
  | .v6 (group := hga) =>
    match r2 with
    | .v6 (group := hgb) =>
      rw [hga, Result.ok.injEq] at hgb; subst hgb
      exact ⟨rfl, rfl⟩

theorem source_invalid_to_run {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool}
    (h : source_invalid source d = ok out) :
    SourceInvalidRun source d out (1 + 1) := by
  unfold source_invalid at h
  cases source with
  | V4 a =>
    simp only [lift, bind_ok] at h
    obtain ⟨grp, hg, h1⟩ := Library.bind_ok_inv h
    obtain ⟨hi8, h24, hret⟩ := Library.bind_ok_inv h1
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .v4 hg h24
  | V6 a =>
    simp only [lift, bind_ok] at h
    obtain ⟨grp, hg, hret⟩ := Library.bind_ok_inv h
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .v6 hg

theorem source_invalid_of_run {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool} {steps : Nat}
    (run : SourceInvalidRun source d out steps) :
    source_invalid source d = ok out := by
  unfold source_invalid
  match run with
  | .v4 (group := hg) (shift24 := h24) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok, h24, bind_ok]
  | .v6 (group := hg) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]

/-- `source_invalid` returns `out` if and only if a `SourceInvalidRun` yields `out`. -/
theorem source_invalid_effect (source : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Bool) :
    source_invalid source d = ok out ↔ SourceInvalidRun source d out (1 + 1) :=
  ⟨source_invalid_to_run, source_invalid_of_run⟩

end UdpEffect
