import FictionetLayerUdp.Groups.options_in
import UdpLayer.Effect.Octet
import Library

/-! # `options_in`, the one place proofs read it

`options_in d` reads the IP version from octet 0 of `d.packet` to determine the
fixed header length (40 for IPv6, 20 otherwise), checks the bounds and IPv6
payload length limit, and slices either the options range `fixed..start` or the
empty prefix `0..0`.

`options_in_effect` states its run as `OptionsInRun`, summing the call step
with `octet`. This is the only file that unfolds `options_in`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Computing the fixed IP header length from octet 0 of `d.packet`. -/
inductive OptionsFixed (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    Usize → Nat → Prop
  | mk {b0 ver : U8} {w_oct : Nat}
      (octet_run : OctetRun d.packet 0#usize b0 w_oct)
      (shift : b0 >>> 4#i32 = ok ver) :
      OptionsFixed d (if ver = 6#u8 then 40#usize else 20#usize) w_oct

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

/-- What a run of `options_in` answers and the steps it takes. -/
inductive OptionsInRun (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    Slice U8 → Nat → Prop
  | mk {fixed : Usize} {out : Slice U8} {w_oct : Nat}
      (fixed_run : OptionsFixed d fixed w_oct)
      (slice_run : OptionsSlice d fixed out) :
      OptionsInRun d out (1 + w_oct)

private theorem options_fixed_det {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {f1 f2 : Usize} {w1 w2 : Nat}
    (r1 : OptionsFixed d f1 w1) (r2 : OptionsFixed d f2 w2) : f1 = f2 ∧ w1 = w2 := by
  match r1 with
  | .mk (octet_run := ho1) (shift := hs1) =>
    match r2 with
    | .mk (octet_run := ho2) (shift := hs2) =>
      obtain ⟨rfl, rfl⟩ := OctetRun.det ho1 ho2
      rw [hs1, Result.ok.injEq] at hs2
      subst hs2
      exact ⟨rfl, rfl⟩

private theorem options_slice_det {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {fixed : Usize} {o1 o2 : Slice U8}
    (r1 : OptionsSlice d fixed o1) (r2 : OptionsSlice d fixed o2) : o1 = o2 := by
  match r1 with
  | .bad_bounds (invalid := h1) (empty_slice := he1) =>
    match r2 with
    | .bad_bounds (empty_slice := he2) .. => rw [he1, Result.ok.injEq] at he2; exact he2
    | .too_long (valid := h2) .. | .ok (valid := h2) .. => rw [h1] at h2; cases h2
  | .too_long (valid := h1) (sub := hs1) (over := ho1) (empty_slice := he1) =>
    match r2 with
    | .bad_bounds (invalid := h2) .. => rw [h1] at h2; cases h2
    | .too_long (empty_slice := he2) .. => rw [he1, Result.ok.injEq] at he2; exact he2
    | .ok (sub := hs2) (fits := hf2) .. =>
      rw [hs1, Result.ok.injEq] at hs2; subst hs2; exact absurd ho1 hf2
  | .ok (valid := h1) (sub := hs1) (fits := hf1) (range_slice := hr1) =>
    match r2 with
    | .bad_bounds (invalid := h2) .. => rw [h1] at h2; cases h2
    | .too_long (sub := hs2) (over := ho2) .. =>
      rw [hs1, Result.ok.injEq] at hs2; subst hs2; exact absurd ho2 hf1
    | .ok (range_slice := hr2) .. => rw [hr1, Result.ok.injEq] at hr2; exact hr2

/-- Every run of `options_in` produces the same slice and step count. -/
theorem OptionsInRun.det {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {o1 o2 : Slice U8} {s1 s2 : Nat}
    (r1 : OptionsInRun d o1 s1) (r2 : OptionsInRun d o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .mk (fixed_run := hf1) (slice_run := hs1) =>
    match r2 with
    | .mk (fixed_run := hf2) (slice_run := hs2) =>
      obtain ⟨rfl, rfl⟩ := options_fixed_det hf1 hf2
      exact ⟨options_slice_det hs1 hs2, rfl⟩

theorem options_in_to_run {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {out : Slice U8} (h : options_in d = ok out) :
    OptionsInRun d out (1 + 1) := by
  unfold options_in at h
  obtain ⟨b0, hoct, h1⟩ := Library.bind_ok_inv h
  have hro := octet_to_run hoct
  obtain ⟨ver, hsh, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨fixed, hfix, h3⟩ := Library.bind_ok_inv h2
  have hfeq : fixed = if ver = 6#u8 then 40#usize else 20#usize := by
    by_cases hv : ver = 6#u8 <;> simp only [hv, ↓reduceIte, Result.ok.injEq] at hfix ⊢ <;>
      exact hfix.symm
  subst hfeq
  simp only [lift, bind_ok] at h3
  set bad := (((if ver = 6#u8 then 40#usize else 20#usize) > UScalar.cast .Usize d.start) ||
    (UScalar.cast .Usize d.start > UScalar.cast .Usize d.end)) ||
    (UScalar.cast .Usize d.end > Slice.len d.packet) with hbad
  cases hb : bad with
  | true =>
    simp only [hb, ↓reduceIte] at h3
    exact .mk (.mk hro hsh) (.bad_bounds hb h3)
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨diff, hsub, h4⟩ := Library.bind_ok_inv h3
    by_cases hover : diff > LENGTH6_MAX
    · simp only [hover, ↓reduceIte] at h4
      exact .mk (.mk hro hsh) (.too_long hb hsub hover h4)
    · simp only [hover, ↓reduceIte] at h4
      exact .mk (.mk hro hsh) (.ok hb hsub hover h4)

private theorem options_fixed_eval {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {fixed : Usize} {w : Nat} {α : Type} {f : Usize → Result α}
    (h : OptionsFixed d fixed w) :
    (do
      let i ← octet d.packet 0#usize
      let i1 ← i >>> 4#i32
      let fx ← if i1 = 6#u8 then ok 40#usize else ok 20#usize
      f fx) = f fixed := by
  match h with
  | .mk (octet_run := hro) (shift := hsh) =>
    rw [octet_of_run hro, bind_ok, hsh, bind_ok]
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
    {out : Slice U8} {steps : Nat} (run : OptionsInRun d out steps) :
    options_in d = ok out := by
  unfold options_in
  match run with
  | .mk (fixed_run := hf) (slice_run := hs) =>
    exact Eq.trans (options_fixed_eval hf) (options_slice_eval hs)

/-- `options_in` returns `out` if and only if an `OptionsInRun` yields `out`. -/
theorem options_in_effect (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Slice U8) :
    options_in d = ok out ↔ OptionsInRun d out (1 + 1) :=
  ⟨options_in_to_run, options_in_of_run⟩

end UdpEffect
