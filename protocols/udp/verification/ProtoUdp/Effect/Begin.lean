module

public import FictionetProtoUdp.Groups.datagram_quad_be
public import ProtoUdp.Effect.PseudoSum
public import CodecMeaning.Effect.InternetOfTotal
import Library
public import FictionetProtoUdp.Groups.datagram_begin
public import FictionetProtoUdp.Groups.datagram_pseudo_sum
import all FictionetProtoUdp.Groups.datagram_begin

/-! # `datagram::begin`, the one place proofs read it

`begin` sums the pseudo-header with `pseudo_sum`, adds the source port,
destination port, and truncated 16-bit length, and initializes a checksum state
with `Internet::of_total`.

`begin_effect` states its run as `BeginRun`. This is the only file that unfolds
`datagram.begin`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::begin` answers. -/
inductive BeginRun (addresses : datagram.Addresses) (source destination : Std.U16)
    (length : Usize) : fictionet_codec.checksum.Internet → Prop
  | mk {pseudo s1 s2 s3 : U64}
      (pseudo_run : PseudoSumRun addresses length pseudo)
      (add_src : pseudo + UScalar.cast .U64 source = ok s1)
      (add_dst : s1 + UScalar.cast .U64 destination = ok s2)
      (add_len : s2 + UScalar.cast .U64 (UScalar.cast .U16 length) = ok s3) :
      BeginRun addresses source destination length
        (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value s3) none)

theorem begin_to_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {length : Usize} {out : fictionet_codec.checksum.Internet}
    (h : datagram.begin addresses source destination length = ok out) :
    BeginRun addresses source destination length out := by
  unfold datagram.begin at h
  obtain ⟨pseudo, hp, h1⟩ := Library.bind_ok_inv h
  have hrp := pseudo_sum_to_run hp
  simp only [lift, bind_ok] at h1
  obtain ⟨s1, hs1, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨s2, hs2, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨s3, hs3, h4⟩ := Library.bind_ok_inv h3
  rw [CodecEffect.internet_of_total_eq, Result.ok.injEq] at h4
  subst h4
  exact .mk hrp hs1 hs2 hs3

theorem begin_of_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {length : Usize} {out : fictionet_codec.checksum.Internet}
    (run : BeginRun addresses source destination length out) :
    datagram.begin addresses source destination length = ok out := by
  unfold datagram.begin
  match run with
  | .mk (pseudo_run := hrp) (add_src := hs1) (add_dst := hs2) (add_len := hs3) =>
    rw [pseudo_sum_of_run hrp, bind_ok]
    simp only [lift, bind_ok]
    rw [hs1, bind_ok, hs2, bind_ok, hs3, bind_ok, CodecEffect.internet_of_total_eq]

/-- `datagram::begin` returns `out` if and only if a `BeginRun` yields `out`. -/
theorem begin_effect (addresses : datagram.Addresses) (source destination : Std.U16)
    (length : Usize) (out : fictionet_codec.checksum.Internet) :
    datagram.begin addresses source destination length = ok out ↔
      BeginRun addresses source destination length out :=
  ⟨begin_to_run, begin_of_run⟩

end ProtoUdpEffect
