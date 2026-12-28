import FictionetLayerIp
import Library

/-! # `Host::testing6`, the one place proofs read it

`testing6` looks for the first configured place that names an address, and answers whether the
link has yet to say if that address is unique (RFC 4862 section 5.4: a tentative address is not
assigned to an interface). An address that is not configured is not being tested, and one the link
found to be a duplicate or invalid no longer is (section 5.4.5).

`testing6_effect` states a run as `stillTested`. It is the only proof that unfolds
`Host.testing6_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- The configured places from `at` on: each address, whether the link reported it unique, and
whether it refused it. -/
def configuredFrom (six : Configured6) (at_ : Nat) : List (Cidr6 × Bool × Bool) :=
  ((six.addresses.val.zip (six.assigned.val.zip six.refused.val)).take six.len.val).drop at_

/-- The first configured place that names `address` is neither reported unique nor refused. -/
def stillTested (six : Configured6) (address : U128) : Bool :=
  match (configuredFrom six 0).find? (fun place => place.1.address = address) with
  | some place => !place.2.1 && !place.2.2
  | none => false

private theorem testing6_loop_from (address : U128) (six : Configured6) :
    ∀ (fuel : Nat) (at_ : Usize), 8 - at_.val = fuel →
      Host.testing6_loop address six at_ =
        ok (match (configuredFrom six at_.val).find? (fun place => place.1.address = address) with
          | some place => !place.2.1 && !place.2.2
          | none => false) := by
  have places : (six.addresses.val.zip (six.assigned.val.zip six.refused.val)).length = 8 := by
    simp [List.length_zip]
  have size : CONFIGURED6 = ok 8#usize := by
    unfold CONFIGURED6 ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  intro fuel
  induction fuel with
  | zero =>
    intro i rest
    have past : ¬ (i.val < 8) := by omega
    rw [Host.testing6_loop, size]
    have none_ : configuredFrom six i.val = [] := by
      unfold configuredFrom
      exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [none_]
    have off : ¬ (i < 8#usize) := by scalar_tac
    simp only [bind_ok, off, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.find?_nil]
  | succ fuel ih =>
    intro i rest
    rw [Host.testing6_loop, size]
    by_cases more : i.val < six.len.val
    · have small : i.val < 8 := by omega
      obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Array.index_usize_spec six.refused i (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have step : configuredFrom six i.val = (c, b, r) :: configuredFrom six next.val := by
        unfold configuredFrom
        rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega)]
        congr 1
        · simp [List.getElem_take, List.getElem_zip, hcv, hbv, hrv]
        · rw [hnextv]; rfl
      rw [step]
      simp only [bind_ok, show (i < six.len) by scalar_tac, show (i < 8#usize) by scalar_tac,
        decide_true, Bool.and_self, ↓reduceIte, hc]
      by_cases same : c.address = address
      · simp [same, hb, hr]
      · simp only [same, ↓reduceIte, hnext, bind_ok, List.find?_cons, decide_false]
        exact ih next (by scalar_tac)
    · have none_ : configuredFrom six i.val = [] := by
        unfold configuredFrom
        exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
      rw [none_]
      simp [show ¬ (i < six.len) by scalar_tac]

theorem testing6_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (address : U128) :
    Host.testing6 mem host address = ok (stillTested host.six address) :=
  testing6_loop_from address host.six _ 0#usize rfl

/-- An address still tested is a configured one the link has not reported unique. -/
theorem stillTested_place {six : Configured6} {address : U128} (tested : stillTested six address = true) :
    ∃ i, i < six.len.val ∧ ∃ entry, six.addresses.val[i]? = some entry ∧ entry.address = address ∧
      six.assigned.val[i]? = some false := by
  unfold stillTested at tested
  split at tested
  · rename_i place found
    have named : place.1.address = address := by simpa using List.find?_some found
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    simp only [configuredFrom, List.drop_zero, List.getElem?_take] at at_
    grind [List.getElem?_zip_eq_some]
  · simp at tested

end IpEffect
