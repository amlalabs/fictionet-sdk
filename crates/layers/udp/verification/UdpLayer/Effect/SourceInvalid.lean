import FictionetLayerUdp.Groups.source_invalid
import UdpLayer.Effect.NotSingleHost
import Library

/-! # `source_invalid`, the one place proofs read it

`source_invalid source d` tests whether `source` is an invalid datagram source
(multicast/broadcast, directed broadcast, or loopback arriving from outside).

`source_invalid_effect` states its run as `SourceInvalidRun`. This is the only file that unfolds
`source_invalid`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- What a run of `source_invalid` answers. -/
inductive SourceInvalidRun : fictionet_core.addresses.Address →
    fictionet_interface_datagrams.Datagram (Slice U8) → Bool → Prop
  /-- IPv4 source: checks `group4`, directed broadcast, and outside loopback. -/
  | v4 {a : Std.Array U8 4#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool} {hi8 : U32}
      (group : group4 (core.num.U32.from_be_bytes a) = ok grp)
      (shift24 : core.num.U32.from_be_bytes a >>> 24#i32 = ok hi8) :
      SourceInvalidRun (.V4 a) d
        ((grp || sourceIsBroadcast d) || (d.from_outside && (hi8 = 127#u32)))
  /-- IPv6 source: checks `group6` and outside loopback (`::1`). -/
  | v6 {a : Std.Array U8 16#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp : Bool}
      (group : group6 (core.num.U128.from_be_bytes a) = ok grp) :
      SourceInvalidRun (.V6 a) d
        (grp || (d.from_outside && (core.num.U128.from_be_bytes a = 1#u128)))

theorem source_invalid_to_run {source : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool}
    (h : source_invalid source d = ok out) :
    SourceInvalidRun source d out := by
  unfold source_invalid at h
  cases source with
  | V4 a =>
    simp only [lift, bind_ok] at h
    obtain ⟨grp, hg, h1⟩ := Library.bind_ok_inv h
    have hstep : (do
        let hi8 ← core.num.U32.from_be_bytes a >>> 24#i32
        ok ((grp || sourceIsBroadcast d) || (d.from_outside && (hi8 = 127#u32)))) =
        ok out := by
      cases hc : d.source_class <;> simpa only [hc, sourceIsBroadcast, bind_ok] using h1
    obtain ⟨hi8, h24, hret⟩ := Library.bind_ok_inv hstep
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
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool}
    (run : SourceInvalidRun source d out) :
    source_invalid source d = ok out := by
  unfold source_invalid
  match run with
  | .v4 (group := hg) (shift24 := h24) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]
    cases hc : d.source_class <;> simp only [hc, sourceIsBroadcast, bind_ok, h24]
  | .v6 (group := hg) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]

/-- `source_invalid` returns `out` if and only if a `SourceInvalidRun` yields `out`. -/
theorem source_invalid_effect (source : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Bool) :
    source_invalid source d = ok out ↔ SourceInvalidRun source d out :=
  ⟨source_invalid_to_run, source_invalid_of_run⟩

end UdpEffect
