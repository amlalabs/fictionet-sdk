module

public import FictionetProtoUdp.Groups.datagram_zero_checksum_permitted

/-! # `datagram::zero_checksum_permitted`, the one place proofs read it

`zero_checksum_permitted` always permits a zero UDP checksum over IPv4 and
delegates to `ReceiveTunnels::port_enabled` over IPv6.

`zero_checksum_permitted_effect` states both address-family outcomes as
`ZeroChecksumPermittedRun`, carrying the one step the call takes. This is the
only file that unfolds `datagram.zero_checksum_permitted`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::zero_checksum_permitted` answers and the step it takes. -/
inductive ZeroChecksumPermittedRun {T : Type} (inst : datagram.ReceiveTunnels T) :
    datagram.Addresses → Std.U16 → T → Bool → Nat → Prop
  | v4 {source destination : Std.Array U8 4#usize} {dst_port : Std.U16} {tunnels : T} :
      ZeroChecksumPermittedRun inst (.V4 source destination) dst_port tunnels true 1
  | v6 {source destination : Std.Array U8 16#usize} {dst_port : Std.U16} {tunnels : T}
      {out : Bool}
      (enabled : inst.port_enabled tunnels dst_port = ok out) :
      ZeroChecksumPermittedRun inst (.V6 source destination) dst_port tunnels out 1

/-- Every run of `datagram::zero_checksum_permitted` produces the same result and step count. -/
theorem ZeroChecksumPermittedRun.det {T : Type} {inst : datagram.ReceiveTunnels T}
    {addresses : datagram.Addresses} {dst_port : Std.U16} {tunnels : T}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : ZeroChecksumPermittedRun inst addresses dst_port tunnels out1 s1)
    (r2 : ZeroChecksumPermittedRun inst addresses dst_port tunnels out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4, .v4 => exact ⟨rfl, rfl⟩
  | .v6 (enabled := h1), .v6 (enabled := h2) =>
    rw [h1, Result.ok.injEq] at h2
    exact ⟨h2, rfl⟩

theorem zero_checksum_permitted_to_run {T : Type} {inst : datagram.ReceiveTunnels T}
    {addresses : datagram.Addresses} {dst_port : Std.U16} {tunnels : T} {out : Bool}
    (h : datagram.zero_checksum_permitted inst addresses dst_port tunnels = ok out) :
    ZeroChecksumPermittedRun inst addresses dst_port tunnels out 1 := by
  unfold datagram.zero_checksum_permitted at h
  cases addresses with
  | V4 _ _ =>
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .v4
  | V6 _ _ =>
    exact .v6 h

theorem zero_checksum_permitted_of_run {T : Type} {inst : datagram.ReceiveTunnels T}
    {addresses : datagram.Addresses} {dst_port : Std.U16} {tunnels : T}
    {out : Bool} {steps : Nat}
    (run : ZeroChecksumPermittedRun inst addresses dst_port tunnels out steps) :
    datagram.zero_checksum_permitted inst addresses dst_port tunnels = ok out := by
  unfold datagram.zero_checksum_permitted
  match run with
  | .v4 => rfl
  | .v6 (enabled := h) => exact h

/-- `datagram::zero_checksum_permitted` returns `out` if and only if a
`ZeroChecksumPermittedRun` yields `out`. -/
theorem zero_checksum_permitted_effect {T : Type} (inst : datagram.ReceiveTunnels T)
    (addresses : datagram.Addresses) (dst_port : Std.U16) (tunnels : T) (out : Bool) :
    datagram.zero_checksum_permitted inst addresses dst_port tunnels = ok out ↔
      ZeroChecksumPermittedRun inst addresses dst_port tunnels out 1 :=
  ⟨zero_checksum_permitted_to_run, zero_checksum_permitted_of_run⟩

end ProtoUdpEffect
