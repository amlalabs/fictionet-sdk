module

public import FictionetProtoUdp.Groups.datagram_is_v6_eq
public import ProtoUdp.Effect.EqV6

/-! # `datagram::is_v6_eq`, the one place proofs read it

`is_v6_eq` compares an `IpAddress` entry against a sixteen-byte IPv6 target,
returning `false` for `V4` entries and delegating to `eq_v6` for `V6` entries.

`is_v6_eq_effect` states both branches as `IsV6EqRun`, carrying the step count
of the call plus `eq_v6` on the `V6` branch. This is the only file that unfolds
`datagram.is_v6_eq`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::is_v6_eq` answers and the steps it takes. -/
inductive IsV6EqRun : datagram.IpAddress → Std.Array U8 16#usize → Bool → Nat → Prop
  | v4 {addr : Std.Array U8 4#usize} {target : Std.Array U8 16#usize} :
      IsV6EqRun (.V4 addr) target false 1
  | v6 {addr target : Std.Array U8 16#usize} {out : Bool} {w_eq : Nat}
      (eq_run : EqV6Run addr target out w_eq) :
      IsV6EqRun (.V6 addr) target out (1 + w_eq)

/-- Every run of `datagram::is_v6_eq` produces the same result and step count. -/
theorem IsV6EqRun.det {entry : datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : IsV6EqRun entry target out1 s1) (r2 : IsV6EqRun entry target out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4, .v4 => exact ⟨rfl, rfl⟩
  | .v6 (eq_run := h1), .v6 (eq_run := h2) =>
    obtain ⟨rfl, rfl⟩ := EqV6Run.det h1 h2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::is_v6_eq` from its inputs. -/
noncomputable def isV6EqSteps (entry : datagram.IpAddress) (target : Std.Array U8 16#usize) : Nat :=
  open Classical in
  if h : ∃ out w, IsV6EqRun entry target out w then
    h.choose_spec.choose
  else 0

theorem is_v6_eq_to_run {entry : datagram.IpAddress} {target : Std.Array U8 16#usize} {out : Bool}
    (h : datagram.is_v6_eq entry target = ok out) :
    IsV6EqRun entry target out (isV6EqSteps entry target) := by
  have hrun : ∃ w, IsV6EqRun entry target out w := by
    unfold datagram.is_v6_eq at h
    cases entry with
    | V4 addr =>
      have hout := Result.ok.injEq.mp h
      subst hout
      exact ⟨1, .v4⟩
    | V6 addr =>
      exact ⟨_, .v6 (eq_v6_to_run h)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : isV6EqSteps entry target = w := by
    unfold isV6EqSteps
    have hex : ∃ o s, IsV6EqRun entry target o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (IsV6EqRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem is_v6_eq_of_run {entry : datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} {steps : Nat} (run : IsV6EqRun entry target out steps) :
    datagram.is_v6_eq entry target = ok out := by
  unfold datagram.is_v6_eq
  match run with
  | .v4 => rfl
  | .v6 (eq_run := h) => exact eq_v6_of_run h

/-- `datagram::is_v6_eq` returns `out` if and only if an `IsV6EqRun` yields `out`. -/
theorem is_v6_eq_effect (entry : datagram.IpAddress) (target : Std.Array U8 16#usize) (out : Bool) :
    datagram.is_v6_eq entry target = ok out ↔ IsV6EqRun entry target out (isV6EqSteps entry target) :=
  ⟨is_v6_eq_to_run, is_v6_eq_of_run⟩

end ProtoUdpEffect
