import UdpLayer.Effect.Length6Max
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_datagram_options
import DatagramsInterface.Effect.DatagramHasIpv6Header
import FictionetLayerUdp.Groups.LENGTH6_MAX
import Library

/-! # `options_in`, the one place proofs read it

`options_in d` uses the recorded endpoint family to determine the fixed
header length (40 for IPv6, 20 for IPv4), checks the bounds and IPv6
payload length limit, and slices either the options range `fixed..start` or the
empty prefix `0..0`.

`options_in_effect` states its run as `OptionsInRun`. This is the only file that unfolds `options_in`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- The carrier's projection of the option bytes accompanying this datagram. -/
abbrev options_in := DatagramSharedASliceU8.datagram_options

/-- Computing the fixed IP header length from the datagram's endpoint family. -/
inductive OptionsFixed (d : Datagram (Slice U8)) : Usize → Prop
  | mk : OptionsFixed d (if DatagramsEffect.datagramIsIpv6 d then 40#usize else 20#usize)

/-- Bounds check and slicing decision in `options_in` once `fixed` is known. -/
inductive OptionsSlice (d : fictionet_interface_datagrams.Datagram (Slice U8)) (fixed : Usize) :
    Slice U8 → Prop
  /-- Header or datagram bounds are malformed: returns empty slice `..0`. -/
  | bad_bounds {out : Slice U8}
      (invalid : (((fixed > UScalar.cast .Usize d.start) ||
        (UScalar.cast .Usize d.start > UScalar.cast .Usize d.end)) ||
        (UScalar.cast .Usize d.end > Slice.len d.packet)) = true)
      (empty_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) d.packet { «end» := 0#usize } = ok out) :
      OptionsSlice d fixed out
  /-- Payload exceeds `LENGTH6_MAX`: returns empty slice `..0`. -/
  | too_long {diff : Usize} {out : Slice U8}
      (valid : (((fixed > UScalar.cast .Usize d.start) ||
        (UScalar.cast .Usize d.start > UScalar.cast .Usize d.end)) ||
        (UScalar.cast .Usize d.end > Slice.len d.packet)) = false)
      (sub : UScalar.cast .Usize d.end - fixed = ok diff)
      (over : diff > LENGTH6_MAX)
      (empty_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) d.packet { «end» := 0#usize } = ok out) :
      OptionsSlice d fixed out
  /-- Bounds and length are valid: returns `fixed..start`. -/
  | ok {diff : Usize} {out : Slice U8}
      (valid : (((fixed > UScalar.cast .Usize d.start) ||
        (UScalar.cast .Usize d.start > UScalar.cast .Usize d.end)) ||
        (UScalar.cast .Usize d.end > Slice.len d.packet)) = false)
      (sub : UScalar.cast .Usize d.end - fixed = ok diff)
      (fits : ¬ diff > LENGTH6_MAX)
      (range_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) d.packet
        { start := fixed, «end» := UScalar.cast .Usize d.start } = ok out) :
      OptionsSlice d fixed out

/-- What a run of `options_in` answers. -/
inductive OptionsInRun (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    Slice U8 → Prop
  | mk {fixed : Usize} {out : Slice U8}
      (fixed_run : OptionsFixed d fixed)
      (slice_run : OptionsSlice d fixed out) :
      OptionsInRun d out

private theorem options_max_eq : UScalar.cast .Usize core.num.U16.MAX = LENGTH6_MAX := by
  apply UScalar.eq_of_val_eq
  rw [U16.cast_Usize_val_eq, UdpLayerSend.length6_val]
  rfl

theorem options_in_to_run {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : Slice U8} (h : options_in d = ok out) :
    OptionsInRun d out := by
  unfold options_in DatagramSharedASliceU8.datagram_options at h
  rw [DatagramsEffect.datagram_has_ipv6_header_eq, bind_ok] at h
  obtain ⟨fixed, hfix, h3⟩ := Library.bind_ok_inv h
  have hfeq : fixed =
      if DatagramsEffect.datagramIsIpv6 d then 40#usize else 20#usize := by
    cases hf : DatagramsEffect.datagramIsIpv6 d <;> simp [hf] at hfix ⊢ <;>
      exact hfix.symm
  subst hfeq
  simp only [options_max_eq, lift, bind_ok] at h3
  set bad := (((if DatagramsEffect.datagramIsIpv6 d then 40#usize else 20#usize) >
      UScalar.cast .Usize d.start) ||
    (UScalar.cast .Usize d.start > UScalar.cast .Usize d.end)) ||
    (UScalar.cast .Usize d.end > Slice.len d.packet) with hbad
  cases hb : bad with
  | true =>
    simp only [hb, ↓reduceIte] at h3
    exact .mk .mk (.bad_bounds hb h3)
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨diff, hsub, h4⟩ := Library.bind_ok_inv h3
    by_cases hover : diff > LENGTH6_MAX
    · simp only [hover, ↓reduceIte] at h4
      exact .mk .mk (.too_long hb hsub hover h4)
    · simp only [hover, ↓reduceIte] at h4
      exact .mk .mk (.ok hb hsub hover h4)

private theorem options_fixed_eval {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {fixed : Usize} {α : Type} {f : Usize → Result α}
    (h : OptionsFixed d fixed) :
    (do
      let ipv6 ← DatagramSharedASliceU8.has_ipv6_header d
      let fx ← if ipv6 then ok 40#usize else ok 20#usize
      f fx) = f fixed := by
  cases h
  rw [DatagramsEffect.datagram_has_ipv6_header_eq, bind_ok]
  split <;> simp only [bind_ok]

private theorem options_slice_eval {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {fixed : Usize} {out : Slice U8} (h : OptionsSlice d fixed out) :
    (do
      let start ← lift (UScalar.cast .Usize d.start)
      let «end» ← lift (UScalar.cast .Usize d.end)
      let i2 := Slice.len d.packet
      if ((fixed > start) || (start > «end»)) || («end» > i2) then
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) d.packet { «end» := 0#usize }
      else do
        let i3 ← «end» - fixed
        if i3 > LENGTH6_MAX then
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice U8) d.packet { «end» := 0#usize }
        else
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) d.packet
            { start := fixed, «end» := start }) = ok out := by
  simp only [lift, bind_ok]
  match h with
  | .bad_bounds (invalid := hb) (empty_slice := he) =>
    simp only [hb, ↓reduceIte]
    exact he
  | .too_long (valid := hb) (sub := hsub) (over := hover) (empty_slice := he) =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hover, ↓reduceIte]
    exact he
  | .ok (valid := hb) (sub := hsub) (fits := hfits) (range_slice := hr) =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [hsub, bind_ok]
    simp only [hfits, ↓reduceIte]
    exact hr

theorem options_in_of_run {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : Slice U8} (run : OptionsInRun d out) :
    options_in d = ok out := by
  unfold options_in DatagramSharedASliceU8.datagram_options
  rw [options_max_eq]
  simp only [lift, bind_ok]
  match run with
  | .mk (fixed_run := hf) (slice_run := hs) =>
    rw [options_fixed_eval hf]
    simpa only [lift, bind_ok] using options_slice_eval hs

/-- `options_in` returns `out` if and only if an `OptionsInRun` yields `out`. -/
theorem options_in_effect (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Slice U8) :
    options_in d = ok out ↔ OptionsInRun d out :=
  ⟨options_in_to_run, options_in_of_run⟩

end UdpEffect
