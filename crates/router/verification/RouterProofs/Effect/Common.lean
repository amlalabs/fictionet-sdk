import Ipv6Write
import Library

/-! # Shared helpers for `Effect` proofs

Small slice and IPv6 configuration helpers shared across `Effect` modules. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace RouterProofs.Effect.Common

/-- Two byte slices with equal underlying lists are equal. -/
theorem slice_eq {a b : Slice U8} (h : a.val = b.val) : a = b :=
  (Slice.eq_iff a b).mpr h

/-- `Slice.update` preserves slice length. -/
theorem slice_update_len {s s1 : Slice U8} {i : Usize} {v : U8}
    (h : Slice.update s i v = ok s1) : s1.length = s.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · obtain rfl := Library.ok_inj h
    simp only [Slice.length, Slice.from_val, List.length_set]

/-- Default IPv6 config used when reading a fixed IPv6 header. -/
def defaultV6Cfg : FictionetSpec.Ip.Ipv6Config :=
  ⟨fun _ => false, fun _ => true, fun _ => 0⟩

end RouterProofs.Effect.Common
