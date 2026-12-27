module

public import FictionetProtoUdp.Groups.datagram_is_v6_eq
public import ProtoUdp.Effect.EqV6
import all FictionetProtoUdp.Groups.datagram_is_v6_eq

/-! # `datagram::is_v6_eq`, the one place proofs read it

`is_v6_eq` compares an `IpAddress` entry against a sixteen-byte IPv6 target,
returning `false` for `V4` entries and delegating to `eq_v6` for `V6` entries.

`is_v6_eq_effect` states both branches as `IsV6EqRun`. This is the only file
that unfolds `datagram.is_v6_eq`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::is_v6_eq` answers. -/
inductive IsV6EqRun : datagram.IpAddress → Std.Array U8 16#usize → Bool → Prop
  | v4 {addr : Std.Array U8 4#usize} {target : Std.Array U8 16#usize} :
      IsV6EqRun (.V4 addr) target false
  | v6 {addr target : Std.Array U8 16#usize} {out : Bool}
      (eq_run : EqV6Run addr target out) :
      IsV6EqRun (.V6 addr) target out

theorem is_v6_eq_to_run {entry : datagram.IpAddress} {target : Std.Array U8 16#usize} {out : Bool}
    (h : datagram.is_v6_eq entry target = ok out) :
    IsV6EqRun entry target out := by
  unfold datagram.is_v6_eq at h
  cases entry with
  | V4 addr =>
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .v4
  | V6 addr =>
    exact .v6 (eq_v6_to_run h)

theorem is_v6_eq_of_run {entry : datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} (run : IsV6EqRun entry target out) :
    datagram.is_v6_eq entry target = ok out := by
  unfold datagram.is_v6_eq
  match run with
  | .v4 => rfl
  | .v6 (eq_run := h) => exact eq_v6_of_run h

/-- `datagram::is_v6_eq` returns `out` if and only if an `IsV6EqRun` yields `out`. -/
theorem is_v6_eq_effect (entry : datagram.IpAddress) (target : Std.Array U8 16#usize) (out : Bool) :
    datagram.is_v6_eq entry target = ok out ↔ IsV6EqRun entry target out :=
  ⟨is_v6_eq_to_run, is_v6_eq_of_run⟩

end ProtoUdpEffect
