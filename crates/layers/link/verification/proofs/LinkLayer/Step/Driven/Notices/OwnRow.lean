import LinkLayer.Step.Driven.Notices.Count

/-! # An own address written in its place -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- It leaves whether the host has an address to send from, when the address, state, and anycast flag are the same. -/
theorem own_row_source {s s' : lm.State} {i : Nat} {old new : nd.Own} (read : s.nd.own.val[i]? = some old)
    (write : s'.nd.own.val = s.nd.own.val.set i new) (state : new.state = old.state)
    (addr : new.address = old.address) (anycast : new.anycast = old.anycast)
    (kept : LinkRecord.Keeps [.ndOwn, .due] s s') :
    noSource s'.nd = noSource s.nd := by
  have findEq : ∀ (l : List nd.Own) (k : Nat), l[k]? = some old →
      ((l.set k new).find? isAssigned).map nd.Own.address = (l.find? isAssigned).map nd.Own.address := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        have isA : isAssigned new = isAssigned x := by unfold isAssigned; rw [state, anycast]
        simp only [List.set_cons_zero, List.find?_cons, isA]
        cases isAssigned x <;> simp [addr]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [List.set_cons_succ, List.find?_cons]
        cases isAssigned x
        · exact ih k hk
        · rfl
  unfold noSource sourceIn
  rw [kept.nd_own_len, write, List.take_set]
  by_cases inside : i < s.nd.own_len.val
  · rw [findEq (s.nd.own.val.take s.nd.own_len.val) i (by rw [List.getElem?_take_of_lt inside]; exact read)]
  · rw [List.set_eq_of_length_le (by simp; omega)]

end LinkDriven
