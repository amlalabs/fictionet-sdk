import IpLayer.Effect.Holds6
import CodecMeaning.Emit
import FictionetLayerIp.Groups.path_payload6

/-! Read the IPv6 path payload ceiling. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

/-- An entry with nothing learned. -/
def none6 : Pmtu6 := ⟨0#u32, 0#u64⟩

/-- Slot `i` of the entries `t`. -/
def slot (t : List Pmtu6) (i : Nat) : Pmtu6 := t.getD i none6

/-- An empty IPv6 path MTU cache leaves the link payload ceiling in force. -/
theorem path_payload6_empty (entries : Slice Pmtu6) (link : U32) (destination : U128)
    (now expiry : U64) (empty : entries.length = 0) :
    path_payload6 entries link destination now expiry = ok link := by
  simp [path_payload6, core.slice.Slice.is_empty, empty]

/-- Hashing a destination into a nonempty cache yields a representable index. -/
theorem bucket6_spec (destination : U128) (count : Usize) (positive : 0 < count.val) :
    ∃ rem : U128, destination % UScalar.cast .U128 count = ok rem ∧
      (UScalar.cast .Usize rem : Usize).val = destination.val % count.val := by
  have countVal : (UScalar.cast .U128 count).val = count.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 count (by
      cases System.Platform.numBits_eq <;> simp_all)
  obtain ⟨rem, run, value⟩ := Library.ok_of_spec (UScalar.rem_spec destination
    (y := UScalar.cast .U128 count) (by
      rw [countVal]
      exact Nat.ne_of_gt positive))
  refine ⟨rem, run, ?_⟩
  rw [UScalar.cast_val_eq, value, countVal]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_trans (Nat.mod_lt _ positive) (by scalar_tac)

/-- The link's payload ceiling, reduced to the selected bucket's unexpired estimate. -/
theorem path_payload6_spec (entries : Slice Pmtu6) (link : U32) (destination : U128)
    (now expiry : U64) :
    ∃ r : U32, path_payload6 entries link destination now expiry = ok r ∧
      r.val = (if holds6Spec (slot entries.val (destination.val % entries.length)) now expiry
        then min ((slot entries.val (destination.val % entries.length)).mtu.val - 40) link.val
        else link.val) := by
  by_cases empty : entries.length = 0
  · have noEntries : entries.val = [] := List.length_eq_zero_iff.mp empty
    exact ⟨link, path_payload6_empty entries link destination now expiry empty,
      by simp [noEntries, slot, none6, holds6Spec]⟩
  have positive : 0 < entries.length := Nat.pos_of_ne_zero empty
  obtain ⟨rem, hash, slotVal⟩ := bucket6_spec destination (Slice.len entries) positive
  let pos : Usize := UScalar.cast .Usize rem
  have posLt : pos.val < entries.length := by
    change (UScalar.cast .Usize rem : Usize).val < entries.length
    rw [slotVal]
    exact Nat.mod_lt _ positive
  obtain ⟨entry, entryRead, entryVal⟩ := Library.ok_of_spec (Slice.index_usize_spec entries pos posLt)
  have slotVal' : pos.val = destination.val % entries.length := slotVal
  have slotRead : entry = slot entries.val pos.val := by
    rw [entryVal, slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem posLt]
    rfl
  have nonempty : core.slice.Slice.is_empty entries = ok false := by
    simp [core.slice.Slice.is_empty, empty]
  unfold path_payload6
  rw [nonempty, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  rw [hash, bind_ok, entryRead, bind_ok, holds6_eq, bind_ok, ← slotVal', ← slotRead]
  by_cases hlive : holds6Spec entry now expiry
  · simp only [hlive, ↓reduceIte]
    have sub : (core.num.U32.saturating_sub entry.mtu 40#u32).val = entry.mtu.val - 40 :=
      CodecMeaning.u32_sat_sub_val entry.mtu 40#u32
    by_cases less : core.num.U32.saturating_sub entry.mtu 40#u32 < link
    · refine ⟨core.num.U32.saturating_sub entry.mtu 40#u32, by simp [less], ?_⟩
      have values : (core.num.U32.saturating_sub entry.mtu 40#u32).val < link.val := less
      rw [sub] at values ⊢
      exact (Nat.min_eq_left (Nat.le_of_lt values)).symm
    · refine ⟨link, by simp [less], ?_⟩
      have values : ¬ (core.num.U32.saturating_sub entry.mtu 40#u32).val < link.val := less
      rw [sub] at values
      exact (Nat.min_eq_right (Nat.le_of_not_gt values)).symm
  · simp only [hlive, ↓reduceIte]
    exact ⟨link, rfl, rfl⟩

end IpLayerPmtu
