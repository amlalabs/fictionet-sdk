import FictionetLayerTcp.Groups.destination_group
import Library

/-! # `destination_group`, the one place proofs read it

Whether a typed datagram's destination is a broadcast or multicast address:
IPv4 `224.0.0.0/4` or `255.255.255.255`, IPv6 `ff00::/8` (RFC 1122 section
4.2.3.14; RFC 4291 section 2.7). `destination_group_eq` states it as
`endpointsGroup`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A broadcast or multicast destination. -/
def endpointsGroup : fictionet_interface_datagrams.DatagramEndpoints → Bool
  | .V4 _ destination =>
    decide (destination.val / 2 ^ 28 = 14) || decide (destination.val = 0xFFFFFFFF)
  | .V6 _ destination => decide (destination.val / 2 ^ 120 = 255)

theorem destination_group_eq (e : fictionet_interface_datagrams.DatagramEndpoints) :
    destination_group e = ok (endpointsGroup e) := by
  unfold destination_group
  cases e with
  | V4 s d =>
    obtain ⟨i, hi, hiv, -⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec d 28#i32 (by decide) (by decide))
    have hv : i.val = d.val / 2 ^ 28 := by rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
    simp only [hi, bind_ok, endpointsGroup, ok.injEq]
    have e14 : (i = 14#u32) ↔ d.val / 2 ^ 28 = 14 :=
      ⟨fun h => by rw [← hv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hv, h]; rfl)⟩
    have emax : (d = core.num.U32.MAX) ↔ d.val = 0xFFFFFFFF :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
    by_cases a : d.val / 2 ^ 28 = 14 <;> by_cases b : d.val = 0xFFFFFFFF <;>
      simp [a, b, e14, emax]
  | V6 s d =>
    obtain ⟨i, hi, hiv, -⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec d 120#i32 (by decide) (by decide))
    have hv : i.val = d.val / 2 ^ 120 := by rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
    simp only [hi, bind_ok, endpointsGroup, ok.injEq]
    have e255 : (i = 255#u128) ↔ d.val / 2 ^ 120 = 255 :=
      ⟨fun h => by rw [← hv, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hv, h]; rfl)⟩
    by_cases a : d.val / 2 ^ 120 = 255 <;> simp [a, e255]

end TcpEffect
