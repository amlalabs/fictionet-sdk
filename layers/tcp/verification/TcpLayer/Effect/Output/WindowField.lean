import FictionetLayerTcp.Groups.output_Conn_window_field
import Library

/-! # `Conn::window_field`, the one place proofs read it

`window_field` encodes the 16-bit TCP window field from `window_offered`:
unshifted clamped to `65535` on SYN segments, and right-shifted by
`receive_shift` then clamped to `65535` otherwise.

`window_field_effect` states both outcomes as `WindowFieldRun`. This is the
only file that unfolds `output.Conn.window_field`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `window_field` answers. -/
inductive WindowFieldRun (self : conn.Conn B E) (flags : U8) : U16 → Prop
  | syn {offered clamped : U64}
      (is_syn : (flags &&& arrive.SYN) ≠ 0#u8)
      (offered_ok : conn.Conn.window_offered iR iM eR eM self = ok offered)
      (clamp_ok : seq.min64 offered 65535#u64 = ok clamped) :
      WindowFieldRun self flags (UScalar.cast .U16 clamped)
  | scaled {offered shifted clamped : U64}
      (not_syn : (flags &&& arrive.SYN) = 0#u8)
      (offered_ok : conn.Conn.window_offered iR iM eR eM self = ok offered)
      (shift_ok : (offered >>> self.incarnation.agreed.receive_shift) = ok shifted)
      (clamp_ok : seq.min64 shifted 65535#u64 = ok clamped) :
      WindowFieldRun self flags (UScalar.cast .U16 clamped)

/-- `WindowFieldRun` is deterministic. -/
theorem WindowFieldRun.det {self : conn.Conn B E} {flags : U8} {r1 r2 : U16}
    (h1 : WindowFieldRun iR iM eR eM self flags r1)
    (h2 : WindowFieldRun iR iM eR eM self flags r2) : r1 = r2 := by
  match h1, h2 with
  | .syn (offered_ok := ho1) (clamp_ok := hc1) ..,
    .syn (offered_ok := ho2) (clamp_ok := hc2) .. =>
    rw [ho1, Result.ok.injEq] at ho2
    subst ho2
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    rfl
  | .syn (is_syn := hne) .., .scaled (not_syn := heq) .. => exact absurd heq hne
  | .scaled (not_syn := heq) .., .syn (is_syn := hne) .. => exact absurd heq hne
  | .scaled (offered_ok := ho1) (shift_ok := hs1) (clamp_ok := hc1) ..,
    .scaled (offered_ok := ho2) (shift_ok := hs2) (clamp_ok := hc2) .. =>
    rw [ho1, Result.ok.injEq] at ho2
    subst ho2
    rw [hs1, Result.ok.injEq] at hs2
    subst hs2
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    rfl

theorem window_field_to_run {self : conn.Conn B E} {flags : U8} {out : U16}
    (h : output.Conn.window_field iR iM eR eM self flags = ok out) :
    WindowFieldRun iR iM eR eM self flags out := by
  unfold output.Conn.window_field at h
  simp only [lift, bind_ok] at h
  by_cases hsyn : (flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨offered, ho, h1⟩ := Library.bind_ok_inv h
    obtain ⟨shifted, hs, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨clamped, hc, hret⟩ := Library.bind_ok_inv h2
    have hout := Library.ok_inj hret
    subst hout
    exact .scaled hsyn ho hs hc
  · simp only [bne_iff_ne, ne_eq, hsyn, not_false_eq_true, ↓reduceIte] at h
    obtain ⟨offered, ho, h1⟩ := Library.bind_ok_inv h
    obtain ⟨clamped, hc, hret⟩ := Library.bind_ok_inv h1
    have hout := Library.ok_inj hret
    subst hout
    exact .syn hsyn ho hc

theorem window_field_of_run {self : conn.Conn B E} {flags : U8} {out : U16}
    (run : WindowFieldRun iR iM eR eM self flags out) :
    output.Conn.window_field iR iM eR eM self flags = ok out := by
  unfold output.Conn.window_field
  simp only [lift, bind_ok]
  match run with
  | .syn (is_syn := hne) (offered_ok := ho) (clamp_ok := hc) =>
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    rw [ho, bind_ok, hc, bind_ok]
  | .scaled (not_syn := heq) (offered_ok := ho) (shift_ok := hs) (clamp_ok := hc) =>
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [ho, bind_ok, hs, bind_ok, hc, bind_ok]

/-- The effect lemma of `window_field`, the only proof that unfolds it. -/
theorem window_field_effect (self : conn.Conn B E) (flags : U8) (out : U16) :
    output.Conn.window_field iR iM eR eM self flags = ok out ↔
      WindowFieldRun iR iM eR eM self flags out :=
  ⟨window_field_to_run iR iM eR eM, window_field_of_run iR iM eR eM⟩

end TcpEffect
