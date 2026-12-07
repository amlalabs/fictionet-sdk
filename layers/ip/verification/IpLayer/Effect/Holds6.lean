import FictionetLayerIp.Groups.holds6
import Library

/-! Read whether the IPv6 path MTU entry holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

/-- Whether an IPv6 path MTU entry holds at `now` for expiry duration `expiry`. -/
def holds6Spec (e : Pmtu6) (now expiry : U64) : Prop :=
  e.mtu.val ≠ 0 ∧ now.val - e.too_big_at.val < expiry.val

instance (e : Pmtu6) (now expiry : U64) : Decidable (holds6Spec e now expiry) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact boolean readback of `holds6`. -/
theorem holds6_eq (entry : Pmtu6) (now expiry : U64) :
    holds6 entry now expiry = ok (decide (holds6Spec entry now expiry)) := by
  unfold holds6 holds6Spec
  simp only [lift, bind_ok]
  apply congrArg ok
  have hsub : (core.num.U64.saturating_sub now entry.too_big_at).val = now.val - entry.too_big_at.val :=
    Library.u64_saturating_sub_val now entry.too_big_at
  have hlt : (core.num.U64.saturating_sub now entry.too_big_at < expiry) ↔
      now.val - entry.too_big_at.val < expiry.val := by
    change (core.num.U64.saturating_sub now entry.too_big_at).val < expiry.val ↔ _
    rw [hsub]
  have hne : (entry.mtu ≠ 0#u32) ↔ entry.mtu.val ≠ 0 :=
    ⟨fun h hv => h (UScalar.eq_of_val_eq hv), fun hv h => hv (congrArg UScalar.val h)⟩
  by_cases h1 : entry.mtu.val ≠ 0 <;> by_cases h2 : now.val - entry.too_big_at.val < expiry.val
  · simp [h1, h2, hne.mpr h1, hlt.mpr h2]
  · simp [h1, h2, show ¬ (core.num.U64.saturating_sub now entry.too_big_at < expiry) from fun c => h2 (hlt.mp c)]
  · simp [show entry.mtu = 0#u32 from Classical.byContradiction fun c => h1 (hne.mp c)]
  · simp [show entry.mtu = 0#u32 from Classical.byContradiction fun c => h1 (hne.mp c)]

end IpLayerPmtu
