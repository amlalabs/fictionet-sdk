module

public import FictionetProtoUdp.Groups.datagram_quad_be
public import ProtoUdp.Effect.QuadBe
public import ProtoUdp.Effect.Quads16Be
import Library

/-! # `datagram::pseudo_sum`, the one place proofs read it

`pseudo_sum` sums the pseudo-header fields (source address, destination address,
protocol number, and UDP length) for either IPv4 or IPv6 addresses.

`pseudo_sum_effect` states both address-family outcomes as `PseudoSumRun`,
carrying the step count of the call plus its address-summing helper calls. This
is the only file that unfolds `datagram.pseudo_sum`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Adding the two address sums, protocol number, and widened length in `pseudo_sum`. -/
inductive PseudoTail (src_sum dst_sum len_u64 : U64) : U64 → Prop
  | mk {s1 s2 out : U64}
      (add_addrs : src_sum + dst_sum = ok s1)
      (add_proto : s1 + UScalar.cast .U64 datagram.PROTOCOL = ok s2)
      (add_len : s2 + len_u64 = ok out) :
      PseudoTail src_sum dst_sum len_u64 out

/-- What a run of `datagram::pseudo_sum` answers and the steps it takes. -/
inductive PseudoSumRun : datagram.Addresses → Usize → U64 → Nat → Prop
  | v4 {source destination : Std.Array U8 4#usize} {length : Usize} {out : U64}
      (tail : PseudoTail (quadBeValue source) (quadBeValue destination)
        (UScalar.cast .U64 (UScalar.cast .U16 length)) out) :
      PseudoSumRun (.V4 source destination) length out (1 + 1 + 1)
  | v6 {source destination : Std.Array U8 16#usize} {length : Usize} {out : U64}
      (tail : PseudoTail (quads16BeValue source) (quads16BeValue destination)
        (UScalar.cast .U64 (UScalar.cast .U32 length)) out) :
      PseudoSumRun (.V6 source destination) length out (1 + 5 + 5)

/-- Exact step count of `datagram::pseudo_sum` from its address family. -/
def pseudoSumSteps : datagram.Addresses → Nat
  | .V4 _ _ => 3
  | .V6 _ _ => 11

private theorem pseudo_tail_det {a b l out1 out2 : U64}
    (r1 : PseudoTail a b l out1) (r2 : PseudoTail a b l out2) : out1 = out2 := by
  match r1, r2 with
  | .mk (add_addrs := h1a) (add_proto := h2a) (add_len := h3a),
    .mk (add_addrs := h1b) (add_proto := h2b) (add_len := h3b) =>
    rw [h1a, Result.ok.injEq] at h1b
    subst h1b
    rw [h2a, Result.ok.injEq] at h2b
    subst h2b
    rw [h3a, Result.ok.injEq] at h3b
    exact h3b

/-- Every run of `datagram::pseudo_sum` produces the same value and step count. -/
theorem PseudoSumRun.det {addresses : datagram.Addresses} {length : Usize}
    {out1 out2 : U64} {s1 s2 : Nat}
    (r1 : PseudoSumRun addresses length out1 s1)
    (r2 : PseudoSumRun addresses length out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4 (tail := hta), .v4 (tail := htb) =>
    exact ⟨pseudo_tail_det hta htb, rfl⟩
  | .v6 (tail := hta), .v6 (tail := htb) =>
    exact ⟨pseudo_tail_det hta htb, rfl⟩

theorem pseudo_sum_to_run {addresses : datagram.Addresses} {length : Usize} {out : U64}
    (h : datagram.pseudo_sum addresses length = ok out) :
    PseudoSumRun addresses length out (pseudoSumSteps addresses) := by
  unfold datagram.pseudo_sum at h
  cases addresses with
  | V4 source destination =>
    dsimp only at h
    rw [quad_be_eq, bind_ok, quad_be_eq, bind_ok] at h
    obtain ⟨s1, hs1, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    obtain ⟨s2, hs2, hs3⟩ := Library.bind_ok_inv h1
    exact .v4 (.mk hs1 hs2 hs3)
  | V6 source destination =>
    dsimp only at h
    rw [quads16_be_eq, bind_ok, quads16_be_eq, bind_ok] at h
    obtain ⟨s1, hs1, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    obtain ⟨s2, hs2, hs3⟩ := Library.bind_ok_inv h1
    exact .v6 (.mk hs1 hs2 hs3)

private theorem pseudo_tail_eval {a b l out : U64} (h : PseudoTail a b l out) :
    (do
      let s1 ← a + b
      let s2 ← s1 + UScalar.cast .U64 datagram.PROTOCOL
      s2 + l) = ok out := by
  match h with
  | .mk (add_addrs := h1) (add_proto := h2) (add_len := h3) =>
    rw [h1, bind_ok, h2, bind_ok, h3]

theorem pseudo_sum_of_run {addresses : datagram.Addresses} {length : Usize}
    {out : U64} {steps : Nat} (run : PseudoSumRun addresses length out steps) :
    datagram.pseudo_sum addresses length = ok out := by
  unfold datagram.pseudo_sum
  match run with
  | .v4 (tail := htail) =>
    dsimp only
    rw [quad_be_eq, bind_ok, quad_be_eq, bind_ok]
    simpa only [lift, bind_ok] using pseudo_tail_eval htail
  | .v6 (tail := htail) =>
    dsimp only
    rw [quads16_be_eq, bind_ok, quads16_be_eq, bind_ok]
    simpa only [lift, bind_ok] using pseudo_tail_eval htail

/-- `datagram::pseudo_sum` returns `out` if and only if a `PseudoSumRun` yields `out`. -/
theorem pseudo_sum_effect (addresses : datagram.Addresses) (length : Usize) (out : U64) :
    datagram.pseudo_sum addresses length = ok out ↔
      PseudoSumRun addresses length out (pseudoSumSteps addresses) :=
  ⟨pseudo_sum_to_run, pseudo_sum_of_run⟩

theorem protocol_eq : datagram.PROTOCOL = 17#u8 := by simp [datagram.PROTOCOL]

end ProtoUdpEffect
