import FictionetLayerIp.Groups.given_Routing_Insts_CoreCmpPartialEqRouting_eq
import FictionetLayerIp.Groups.Cidr4_Insts_CoreCmpPartialEqCidr4_eq
import FictionetLayerIp.Groups.Cidr6_Insts_CoreCmpPartialEqCidr6_eq
import Library

/-! # Two configurations compared

The comparisons Rust derives for the addresses with their prefix lengths and for the routes the
program gave: they answer whether the two are the same. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpGiven

private theorem all_same {T : Type} [DecidableEq T] {same : T × T → Result Bool}
    (reads : ∀ p, same p = ok (decide (p.1 = p.2))) :
    ∀ a b : List T, a.length = b.length → List.allM same (List.zip a b) = ok (decide (a = b))
  | [], [], _ => rfl
  | [], _ :: _, no => by simp at no
  | _ :: _, [], no => by simp at no
  | x :: xs, y :: ys, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [List.zip_cons_cons, List.allM_cons, reads, List.cons.injEq]
    by_cases eq : x = y
    · simp [eq, all_same reads xs ys lengths]
    · simp only [eq, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, false_and]; rfl

/-- Two arrays compared, where the comparison of two members says whether they are the same. -/
private theorem arrays_eq {T : Type} [DecidableEq T] {n : Usize} (inst : core.cmp.PartialEq T T)
    (reads : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (default_ : inst.ne = core.cmp.PartialEq.ne.trait_default inst) (a b : Std.Array T n) :
    core.array.equality.PartialEqArray.eq inst a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have lengths : a.val.length = b.val.length := by rw [a.property, b.property]
  have both : (a = b) ↔ a.val = b.val := ⟨congrArg _, Std.Array.ext _ _⟩
  simp only [Std.Array.length, lengths, ↓reduceIte, both]
  exact all_same (fun p => by
    simp [default_, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, reads]) a.val b.val lengths

open scoped Classical

private theorem cidr4_eq (a b : Cidr4) : Cidr4.Insts.CoreCmpPartialEqCidr4.eq a b = ok (decide (a = b)) := by
  obtain ⟨x, p⟩ := a
  obtain ⟨y, q⟩ := b
  simp only [Cidr4.Insts.CoreCmpPartialEqCidr4.eq, Cidr4.mk.injEq]
  split <;> simp_all

private theorem cidr6_eq (a b : Cidr6) : Cidr6.Insts.CoreCmpPartialEqCidr6.eq a b = ok (decide (a = b)) := by
  obtain ⟨x, p⟩ := a
  obtain ⟨y, q⟩ := b
  simp only [Cidr6.Insts.CoreCmpPartialEqCidr6.eq, Cidr6.mk.injEq]
  split <;> simp_all

private theorem route4_eq (a b : routes.Route4) :
    routes.Route4.Insts.CoreCmpPartialEqRoute4.eq a b = ok (decide (a = b)) := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  simp only [routes.Route4.Insts.CoreCmpPartialEqRoute4.eq, routes.Route4.mk.injEq]
  repeat' split
  all_goals simp_all

private theorem route6_eq (a b : routes.Route6) :
    routes.Route6.Insts.CoreCmpPartialEqRoute6.eq a b = ok (decide (a = b)) := by
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  simp only [routes.Route6.Insts.CoreCmpPartialEqRoute6.eq, routes.Route6.mk.injEq]
  repeat' split
  all_goals simp_all

/-- Two lists of IPv4 addresses with their prefix lengths. -/
theorem cidrs4_same {n : Usize} (a b : Std.Array Cidr4 n) :
    ∃ same, core.array.equality.PartialEqArray.eq Cidr4.Insts.CoreCmpPartialEqCidr4 a b = ok same ∧
      (same = true ↔ a = b) :=
  ⟨_, arrays_eq Cidr4.Insts.CoreCmpPartialEqCidr4 cidr4_eq rfl a b, decide_eq_true_iff⟩

/-- Two lists of IPv6 addresses with their prefix lengths. -/
theorem cidrs6_same {n : Usize} (a b : Std.Array Cidr6 n) :
    ∃ same, core.array.equality.PartialEqArray.eq Cidr6.Insts.CoreCmpPartialEqCidr6 a b = ok same ∧
      (same = true ↔ a = b) :=
  ⟨_, arrays_eq Cidr6.Insts.CoreCmpPartialEqCidr6 cidr6_eq rfl a b, decide_eq_true_iff⟩

/-- Two sets of routes. -/
theorem routing_same (a b : given.Routing) :
    ∃ same, given.Routing.Insts.CoreCmpPartialEqRouting.eq a b = ok same ∧ (same = true ↔ a = b) := by
  refine ⟨decide (a = b), ?_, decide_eq_true_iff⟩
  obtain ⟨_, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _⟩ := b
  simp only [given.Routing.Insts.CoreCmpPartialEqRouting.eq, given.Routing.mk.injEq,
    arrays_eq routes.Route4.Insts.CoreCmpPartialEqRoute4 route4_eq rfl,
    arrays_eq routes.Route6.Insts.CoreCmpPartialEqRoute6 route6_eq rfl, Std.bind_ok]
  repeat' split
  all_goals simp_all

end IpGiven
