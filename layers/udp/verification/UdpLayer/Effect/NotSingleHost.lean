import FictionetLayerUdp.Groups.not_single_host
import Library

/-! # `not_single_host`, the one place proofs read it

`not_single_host source d` tests whether `source` is not a single-host address
(unspecified, loopback, multicast/broadcast, class E, or marked as directed
broadcast / anycast on `d`).

`not_single_host_effect` states its run as `NotSingleHostRun`, summing the call
step with `group4` or `group6`. This is the only file that unfolds
`not_single_host`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `not_single_host` answers and the steps it takes. -/
inductive NotSingleHostRun : fictionet_core.addresses.Address →
    fictionet_interface_datagrams.Datagram (Slice U8) → Bool → Nat → Prop
  /-- IPv4 source: checks top octet, `group4`, directed broadcast flag, and top nibble. -/
  | v4 {a : Std.Array U8 4#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {hi8 hi4 : U32} {grp : Bool}
      (shift24 : core.num.U32.from_be_bytes a >>> 24#i32 = ok hi8)
      (group : group4 (core.num.U32.from_be_bytes a) = ok grp)
      (shift28 : core.num.U32.from_be_bytes a >>> 28#i32 = ok hi4) :
      NotSingleHostRun (.V4 a) d
        (((((hi8 = 0#u32) || (hi8 = 127#u32)) || grp) || d.source_directed_broadcast) ||
          (hi4 = 15#u32)) (1 + 1)
  /-- IPv6 source: checks unspecified, `group6`, and source anycast flag. -/
  | v6 {a : Std.Array U8 16#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool}
      (group : group6 (core.num.U128.from_be_bytes a) = ok grp) :
      NotSingleHostRun (.V6 a) d
        (((core.num.U128.from_be_bytes a = 0#u128) || grp) || d.source_anycast) (1 + 1)

/-- Every run of `not_single_host` produces the same boolean and step count. -/
theorem NotSingleHostRun.det {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : NotSingleHostRun source d b1 s1) (r2 : NotSingleHostRun source d b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .v4 (shift24 := h24a) (group := hga) (shift28 := h28a) =>
    match r2 with
    | .v4 (shift24 := h24b) (group := hgb) (shift28 := h28b) =>
      rw [h24a, Result.ok.injEq] at h24b; subst h24b
      rw [hga, Result.ok.injEq] at hgb; subst hgb
      rw [h28a, Result.ok.injEq] at h28b; subst h28b
      exact ⟨rfl, rfl⟩
  | .v6 (group := hga) =>
    match r2 with
    | .v6 (group := hgb) =>
      rw [hga, Result.ok.injEq] at hgb; subst hgb
      exact ⟨rfl, rfl⟩

theorem not_single_host_to_run {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool}
    (h : not_single_host source d = ok out) :
    NotSingleHostRun source d out (1 + 1) := by
  unfold not_single_host at h
  cases source with
  | V4 a =>
    simp only [lift, bind_ok] at h
    obtain ⟨hi8, h24, h1⟩ := Library.bind_ok_inv h
    obtain ⟨grp, hg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨hi4, h28, hret⟩ := Library.bind_ok_inv h2
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .v4 h24 hg h28
  | V6 a =>
    simp only [lift, bind_ok] at h
    obtain ⟨grp, hg, hret⟩ := Library.bind_ok_inv h
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .v6 hg

theorem not_single_host_of_run {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool} {steps : Nat}
    (run : NotSingleHostRun source d out steps) :
    not_single_host source d = ok out := by
  unfold not_single_host
  match run with
  | .v4 (shift24 := h24) (group := hg) (shift28 := h28) =>
    simp only [lift, bind_ok]
    rw [h24, bind_ok, hg, bind_ok, h28, bind_ok]
  | .v6 (group := hg) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]

/-- `not_single_host` returns `out` if and only if a `NotSingleHostRun` yields `out`. -/
theorem not_single_host_effect (source : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Bool) :
    not_single_host source d = ok out ↔ NotSingleHostRun source d out (1 + 1) :=
  ⟨not_single_host_to_run, not_single_host_of_run⟩

end UdpEffect
