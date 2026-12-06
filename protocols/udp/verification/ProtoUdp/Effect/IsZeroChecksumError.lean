module

public import FictionetProtoUdp.Groups.datagram_is_zero_checksum_error
import Library

/-! # `datagram::is_zero_checksum_error`, the one place proofs read it

`is_zero_checksum_error` returns `true` iff `addresses` is IPv6, `bytes` has at
least a header, its checksum field is zero, and `tunnels` does not enable the
destination port.

`is_zero_checksum_error_effect` states all four outcomes as
`IsZeroChecksumErrorRun`, carrying the one step the call takes. This is the
only file that unfolds `datagram.is_zero_checksum_error`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Reading a 16-bit big-endian field at byte offsets `i0` and `i1` of `bytes`. -/
inductive ZeroErrField (bytes : Slice U8) (i0 i1 : Usize) : Std.U16 → Prop
  | mk {hi lo : U8}
      (hi_byte : Slice.index_usize bytes i0 = ok hi)
      (lo_byte : Slice.index_usize bytes i1 = ok lo) :
      ZeroErrField bytes i0 i1 (core.num.U16.from_be_bytes (Std.Array.make 2#usize [hi, lo]))

/-- Checking the destination port of a zero-checksum IPv6 header against `tunnels`. -/
inductive ZeroErrPortCheck {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8)
    (tunnels : T) : Bool → Prop
  | mk {dst_port : Std.U16} {enabled : Bool}
      (dst_field : ZeroErrField bytes 2#usize 3#usize dst_port)
      (port_ok : inst.port_enabled tunnels dst_port = ok enabled) :
      ZeroErrPortCheck inst bytes tunnels (!enabled)

/-- What a run of `datagram::is_zero_checksum_error` answers and the step it takes. -/
inductive IsZeroChecksumErrorRun {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8) :
    datagram.Addresses → T → Bool → Nat → Prop
  | v4 {source destination : Std.Array U8 4#usize} {tunnels : T} :
      IsZeroChecksumErrorRun inst bytes (.V4 source destination) tunnels false 1
  | short {source destination : Std.Array U8 16#usize} {tunnels : T}
      (below_hdr : Slice.len bytes < udp.HEADER_LEN) :
      IsZeroChecksumErrorRun inst bytes (.V6 source destination) tunnels false 1
  | nonzero {source destination : Std.Array U8 16#usize} {tunnels : T} {csum : Std.U16}
      (at_least_hdr : ¬ Slice.len bytes < udp.HEADER_LEN)
      (csum_field : ZeroErrField bytes 6#usize 7#usize csum)
      (is_nonzero : (csum != 0#u16) = true) :
      IsZeroChecksumErrorRun inst bytes (.V6 source destination) tunnels false 1
  | zero_v6 {source destination : Std.Array U8 16#usize} {tunnels : T} {csum : Std.U16}
      {out : Bool}
      (at_least_hdr : ¬ Slice.len bytes < udp.HEADER_LEN)
      (csum_field : ZeroErrField bytes 6#usize 7#usize csum)
      (is_zero : (csum != 0#u16) = false)
      (port_check : ZeroErrPortCheck inst bytes tunnels out) :
      IsZeroChecksumErrorRun inst bytes (.V6 source destination) tunnels out 1

private theorem zero_err_field_det {bytes : Slice U8} {i0 i1 : Usize} {v1 v2 : Std.U16}
    (r1 : ZeroErrField bytes i0 i1 v1) (r2 : ZeroErrField bytes i0 i1 v2) : v1 = v2 := by
  match r1, r2 with
  | .mk (hi_byte := h0a) (lo_byte := h1a), .mk (hi_byte := h0b) (lo_byte := h1b) =>
    rw [h0a, Result.ok.injEq] at h0b; subst h0b
    rw [h1a, Result.ok.injEq] at h1b; subst h1b
    rfl

private theorem zero_err_port_det {T : Type} {inst : datagram.ReceiveTunnels T}
    {bytes : Slice U8} {tunnels : T} {o1 o2 : Bool}
    (r1 : ZeroErrPortCheck inst bytes tunnels o1)
    (r2 : ZeroErrPortCheck inst bytes tunnels o2) : o1 = o2 := by
  match r1, r2 with
  | .mk (dst_field := hd1) (port_ok := hp1), .mk (dst_field := hd2) (port_ok := hp2) =>
    have hdeq := zero_err_field_det hd1 hd2
    subst hdeq
    rw [hp1, Result.ok.injEq] at hp2
    subst hp2
    rfl

/-- Every run of `datagram::is_zero_checksum_error` produces the same result and step count. -/
theorem IsZeroChecksumErrorRun.det {T : Type} {inst : datagram.ReceiveTunnels T}
    {bytes : Slice U8} {addresses : datagram.Addresses} {tunnels : T}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : IsZeroChecksumErrorRun inst bytes addresses tunnels out1 s1)
    (r2 : IsZeroChecksumErrorRun inst bytes addresses tunnels out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4, .v4 => exact ⟨rfl, rfl⟩
  | .short (below_hdr := _), .short (below_hdr := _) => exact ⟨rfl, rfl⟩
  | .short (below_hdr := h1), .nonzero (at_least_hdr := h2) .. => exact absurd h1 h2
  | .short (below_hdr := h1), .zero_v6 (at_least_hdr := h2) .. => exact absurd h1 h2
  | .nonzero (at_least_hdr := h1) .., .short (below_hdr := h2) => exact absurd h2 h1
  | .nonzero .., .nonzero .. => exact ⟨rfl, rfl⟩
  | .nonzero (csum_field := hf1) (is_nonzero := hn1) ..,
    .zero_v6 (csum_field := hf2) (is_zero := hz2) .. =>
    have heq := zero_err_field_det hf1 hf2
    subst heq
    rw [hn1] at hz2
    exact absurd hz2 (by decide)
  | .zero_v6 (at_least_hdr := h1) .., .short (below_hdr := h2) => exact absurd h2 h1
  | .zero_v6 (csum_field := hf1) (is_zero := hz1) ..,
    .nonzero (csum_field := hf2) (is_nonzero := hn2) .. =>
    have heq := zero_err_field_det hf1 hf2
    subst heq
    rw [hz1] at hn2
    exact absurd hn2 (by decide)
  | .zero_v6 (port_check := hp1) .., .zero_v6 (port_check := hp2) .. =>
    exact ⟨zero_err_port_det hp1 hp2, rfl⟩

theorem is_zero_checksum_error_to_run {T : Type} {inst : datagram.ReceiveTunnels T}
    {bytes : Slice U8} {addresses : datagram.Addresses} {tunnels : T} {out : Bool}
    (h : datagram.is_zero_checksum_error inst bytes addresses tunnels = ok out) :
    IsZeroChecksumErrorRun inst bytes addresses tunnels out 1 := by
  unfold datagram.is_zero_checksum_error at h
  cases addresses with
  | V4 _ _ =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .v4
  | V6 _ _ =>
    simp only [bind_ok, ↓reduceIte] at h
    by_cases hlt : Slice.len bytes < udp.HEADER_LEN
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .short hlt
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨i1, hi1, h1⟩ := Library.bind_ok_inv h
      obtain ⟨i2, hi2, h2⟩ := Library.bind_ok_inv h1
      simp only [lift, bind_ok] at h2
      cases hnz : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [i1, i2]) != 0#u16) with
      | true =>
        simp only [hnz, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        exact .nonzero hlt (.mk hi1 hi2) hnz
      | false =>
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨i3, hi3, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨i4, hi4, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨b1, hb1, hret⟩ := Library.bind_ok_inv h4
        have hout := Result.ok.injEq.mp hret
        subst hout
        have hnot : decide (¬ b1 = true) = !b1 := by cases b1 <;> rfl
        rw [hnot]
        exact .zero_v6 hlt (.mk hi1 hi2) hnz (.mk (.mk hi3 hi4) hb1)

private theorem zero_err_field_eval {bytes : Slice U8} {i0 i1 : Usize} {v : Std.U16} {α : Type}
    {f : Std.U16 → Result α} (h : ZeroErrField bytes i0 i1 v) :
    (do
      let a ← Slice.index_usize bytes i0
      let b ← Slice.index_usize bytes i1
      let u ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [a, b]))
      f u) = f v := by
  match h with
  | .mk (hi_byte := h0) (lo_byte := h1) =>
    rw [h0, bind_ok, h1, bind_ok]
    simp only [lift, bind_ok]

theorem is_zero_checksum_error_of_run {T : Type} {inst : datagram.ReceiveTunnels T}
    {bytes : Slice U8} {addresses : datagram.Addresses} {tunnels : T}
    {out : Bool} {steps : Nat}
    (run : IsZeroChecksumErrorRun inst bytes addresses tunnels out steps) :
    datagram.is_zero_checksum_error inst bytes addresses tunnels = ok out := by
  unfold datagram.is_zero_checksum_error
  match run with
  | .v4 => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  | .short (below_hdr := hlt) => simp only [bind_ok, hlt, ↓reduceIte]
  | .nonzero (at_least_hdr := hge) (csum_field := hf) (is_nonzero := hnz) =>
    simp only [bind_ok, hge, ↓reduceIte]
    refine Eq.trans (zero_err_field_eval hf) ?_
    simp only [hnz, ↓reduceIte]
  | .zero_v6 (at_least_hdr := hge) (csum_field := hf) (is_zero := hz) (port_check := hp) =>
    simp only [bind_ok, hge, ↓reduceIte]
    refine Eq.trans (zero_err_field_eval hf) ?_
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    match hp with
    | .mk (dst_field := hdf) (port_ok := hb1) =>
      refine Eq.trans (zero_err_field_eval hdf) ?_
      rw [hb1, bind_ok]
      congr 1

/-- `datagram::is_zero_checksum_error` returns `out` if and only if an
`IsZeroChecksumErrorRun` yields `out`. -/
theorem is_zero_checksum_error_effect {T : Type} (inst : datagram.ReceiveTunnels T)
    (bytes : Slice U8) (addresses : datagram.Addresses) (tunnels : T) (out : Bool) :
    datagram.is_zero_checksum_error inst bytes addresses tunnels = ok out ↔
      IsZeroChecksumErrorRun inst bytes addresses tunnels out 1 :=
  ⟨is_zero_checksum_error_to_run, is_zero_checksum_error_of_run⟩

end ProtoUdpEffect
