import FictionetLayerIp.Groups.icmp_Icmp_place
import IpLayer.Lemmas.Wire

/-! Ring indices and the physical slot read by native ICMP. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerReroute

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Distinct positions of the ring hold distinct places. -/
theorem ring_index_inj (start count i j : Nat) (hi : i < count) (hj : j < count)
    (h : (start + i) % count = (start + j) % count) : i = j := by
  have hc : 0 < count := by omega
  have h1 := Nat.div_add_mod (start + i) count
  have h2 := Nat.div_add_mod (start + j) count
  have hq : (start + i) / count = (start + j) / count ∨ True := Or.inr trivial
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exfalso
    have hlt : (start + i) / count ≤ (start + j) / count := Nat.div_le_div_right (by omega)
    have hmul : count * ((start + j) / count - (start + i) / count) = j - i := by
      rw [Nat.mul_sub]; omega
    by_cases hz : (start + j) / count - (start + i) / count = 0
    · rw [hz, Nat.mul_zero] at hmul; omega
    · have hge := Nat.mul_le_mul_left count (show 1 ≤ (start + j) / count - (start + i) / count by omega)
      rw [Nat.mul_one, hmul] at hge; omega
  · exact hij
  · exfalso
    have hlt : (start + j) / count ≤ (start + i) / count := Nat.div_le_div_right (by omega)
    have hmul : count * ((start + i) / count - (start + j) / count) = i - j := by
      rw [Nat.mul_sub]; omega
    by_cases hz : (start + i) / count - (start + j) / count = 0
    · rw [hz, Nat.mul_zero] at hmul; omega
    · have hge := Nat.mul_le_mul_left count (show 1 ≤ (start + i) / count - (start + j) / count by omega)
      rw [Nat.mul_one, hmul] at hge; omega

/-- `Icmp::place` of the `i`-th owed message. -/
theorem place_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize)
    (hs : q.start.val < q.count.val) (hi : i.val < q.count.val)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ at', icmp.Icmp.place mem q i = ok at' ∧ at'.val = (q.start.val + i.val) % q.count.val := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := q.start) (y := i)
    (by rw [UScalar.max_USize_eq]; omega))
  have hav' : a.val = q.start.val + i.val := hav
  unfold icmp.Icmp.place
  rw [ha, bind_ok]
  by_cases hge : a >= q.count
  · have hge' : q.count.val ≤ a.val := (UScalar.le_equiv _ _).mp hge
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := q.count) hge')
    refine ⟨r, by simp only [hge, ↓reduceIte, hr], ?_⟩
    have hrv' : r.val = a.val - q.count.val := hrv.1
    rw [hrv', hav']
    have : q.start.val + i.val = (q.start.val + i.val - q.count.val) + q.count.val := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : a.val < q.count.val := by
      have := mt (UScalar.le_equiv q.count a).mpr hge
      simp at this; omega
    refine ⟨a, by simp only [hge, ↓reduceIte], ?_⟩
    rw [hav', Nat.mod_eq_of_lt (by omega)]

end IpLayerReroute
