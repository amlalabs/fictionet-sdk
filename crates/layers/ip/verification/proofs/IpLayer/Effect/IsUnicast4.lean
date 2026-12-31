import FictionetLayerIp.Groups.routes_is_unicast4
import IpLayer.Effect.Constants
import Library

/-! # `routes::is_unicast4` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

theorem is_unicast4_run (dst : U32) :
    routes.is_unicast4 dst = ok (decide
      (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14 ∧ dst.val ≠ 2852061183)) := by
  unfold routes.is_unicast4
  obtain ⟨s, run, val, _⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 24#i32) (by decide) (by decide))
  obtain ⟨t, run', val', _⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 28#i32) (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at val val'
  rw [run, bind_ok, run', bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have h0 : s = 0#u32 ↔ s.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have h127 : s = 127#u32 ↔ s.val = 127 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have hLocal : dst = LINK_LOCAL_BROADCAST ↔ dst.val = 2852061183 := by
    rw [link_local_broadcast_eq]; exact ⟨fun eq => eq ▸ rfl, fun eq => UScalar.eq_of_val_eq eq⟩
  simp only [Ne, h0, h127, hLocal]
  change ((s.val ≠ 0 ∧ s.val ≠ 127) ∧ t.val < 14) ∧ _ ↔ _
  rw [val, val', and_assoc, and_assoc]
  rfl

end IpEffect
