import IpWork.AddrsValid
import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.Host_add4
import FictionetLayerIpCounted.Host_add6

/-! Bounds for adding one address. The storage callback supplies the table's
capacity; the validation walk is over the resulting bounded prefix. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

private theorem empty4_len (s : Slice Cidr4)
    (h : lift (Array.to_slice (Std.Array.empty Cidr4)) = ok s) :
    (Slice.len s).val = 0 := by
  simp only [Aeneas.Std.lift, ok.injEq] at h
  subst s
  rfl

private theorem empty6_len (s : Slice Cidr6)
    (h : lift (Array.to_slice (Std.Array.empty Cidr6)) = ok s) :
    (Slice.len s).val = 0 := by
  simp only [Aeneas.Std.lift, ok.injEq] at h
  subst s
  rfl

private theorem singleton6_len (cidr : Cidr6) (s : Slice Cidr6)
    (h : lift (Array.to_slice (Array.make 1#usize [cidr])) = ok s) :
    (Slice.len s).val = 1 := by
  simp only [Aeneas.Std.lift, ok.injEq] at h
  subst s
  rfl

private theorem update4_len (s t : Slice Cidr4) (i : Usize) (x : Cidr4)
    (h : Slice.update s i x = ok t) : t.length = s.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · simp only [ok.injEq] at h
    subst t
    simp [Slice.length, Slice.from_val, List.length_set]

private theorem validation_prefix_cost (s : Slice Cidr4) (t : Slice Cidr6) (n : Nat)
    (hs : s.length ≤ n) (ht : t.length = 0) :
    1 + ((s.length - (0#usize).val) * (2 + s.length * 2) + (t.length - (0#usize).val)) ≤
      3 + n * (2 + n * 2) - 1 - 1 := by
  have mulBound : s.length * (2 + s.length * 2) ≤ n * (2 + n * 2) :=
    Nat.mul_le_mul hs (by omega)
  have zeroVal : (0#usize).val = 0 := rfl
  simp only [zeroVal, Nat.sub_zero, ht, Nat.add_zero]
  omega

theorem Host.add4.work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cidr : Cidr4) (n : Nat)
    (capacity : ∀ s back,
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut self.v4 = ok (s, back) →
      (Slice.len s).val ≤ n) :
    Bounded (Host.add4 mem self cidr) (3 + n * (2 + n * 2)) := by
  have emptyLen := empty6_len
  have updateFrame := update4_len
  unfold Host.add4
  bound_walk_split
  bound_prep
  all_goals first | scalar_tac | omega |
    (simp only [Slice.len_val] at *; apply validation_prefix_cost <;> omega)

theorem Host.add6.work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cidr : Cidr6) :
    Bounded (Host.add6 mem self cidr) 4 := by
  have emptyLen := empty4_len
  have singletonLen := singleton6_len cidr
  unfold Host.add6
  bound_done_split

end fictionet_layer_ip.Counted
