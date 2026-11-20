import Http1Reference.ListSyntax

/-! # `#element` read one step at a time

`listGo` reads a list (RFC 9110 5.6.1) the way `field::list` does: one round
per element or comma, with the flags `field::list` keeps (`first`: no element
was read yet; `open`: an element may stand here; `bound`: whitespace here must
lead to a comma). It is written on spec octets only. -/

namespace Http1Bridge.Field

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-- One round of `field::list` on the octets `s` that follow the cursor. The fuel
is one more than the octets left. -/
def listGo {α : Type} (scan : Bytes → Option (α × Bytes)) (sender : Bool) :
    Nat → Bool → Bool → Bool → Bytes → Option (List α)
  | 0, _, _, _, _ => none
  | fuel + 1, first, open_, bound, s =>
    let space := startsWs s
    match s.dropWhile isWsp with
    | [] => if (!(space && bound) && (!sender || !open_ || first)) then some [] else none
    | x :: r =>
      if x == bComma then
        if sender && open_ then none else listGo scan sender fuel first true false r
      else if open_ && !(space && bound) then
        match scan (x :: r) with
        | none => none
        | some (a, rest) => (listGo scan sender fuel false false true rest).map (a :: ·)
      else none

private theorem startsWs_dropped (s : Bytes) : startsWs (s.dropWhile isWsp) = false := by
  cases hd : s.dropWhile isWsp with
  | nil => rfl
  | cons x r => exact dropWhile_head isWsp s x r hd

private theorem startsWs_empty_drop (s : Bytes) (hd : s.dropWhile isWsp = []) :
    startsWs s = !s.isEmpty := by
  cases s with
  | nil => rfl
  | cons x r =>
    cases hx : isWsp x with
    | false => simp [hx] at hd
    | true => simp [startsWs, hx]

private theorem listGo_after_comma {α : Type} (scan : Bytes → Option (α × Bytes))
    (sender first : Bool) (fuel : Nat) (s : Bytes) :
    listGo scan sender fuel first true false s =
      listGo scan sender fuel first true true (s.dropWhile isWsp) := by
  have hs := startsWs_dropped s
  have hd : (s.dropWhile isWsp).dropWhile isWsp = s.dropWhile isWsp :=
    dropWhile_of_head isWsp _ (dropWhile_head isWsp s)
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [listGo, hs, hd]; cases s.dropWhile isWsp <;> simp

private theorem listGo_recipient_states {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (s : Bytes) :
    (∀ fuel refFuel first, s.length < fuel → s.length < refFuel →
      listGo scan false fuel first true true s = recipientListGo scan refFuel s) ∧
    (∀ fuel refFuel, s.length < fuel → s.length ≤ refFuel →
      listGo scan false fuel false false true s = recipientTail scan refFuel [] s) := by
  induction hn : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    simp only [← hn]
    have tail : ∀ fuel refFuel first, s.length < fuel → s.length ≤ refFuel →
        listGo scan false fuel first false true s = recipientTail scan refFuel [] s := by
      intro fuel refFuel first hf hr
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases hd : s.dropWhile isWsp with
        | nil => simp [listGo, recipientTail, hd, startsWs_empty_drop s hd]
        | cons x r =>
          have hlen : r.length < s.length := by
            have := dropWhile_length_le isWsp s
            rw [hd] at this
            simp only [List.length_cons] at this
            omega
          have hdrop := dropWhile_length_le isWsp r
          have heq := (ih (r.dropWhile isWsp).length (by omega)
            (r.dropWhile isWsp) rfl).1 fuel refFuel first (by omega) (by omega)
          simp [listGo, recipientTail, hd, listGo_after_comma, heq]
    refine ⟨?_, fun fuel refFuel => tail fuel refFuel false⟩
    intro fuel refFuel first hf hr
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases refFuel with
      | zero => omega
      | succ refFuel =>
        cases s with
        | nil => simp [listGo, recipientListGo, startsWs]
        | cons x r =>
          by_cases hx : (x == bComma || isWsp x) = true
          · rw [recipientListGo_empty scan refFuel x r hx]
            have ht := tail (fuel + 1) refFuel first hf (by omega)
            rw [← ht]
            by_cases hw : isWsp x = true
            · simp [listGo, startsWs, hw]
            · have hc : x = bComma := by simpa [hw] using hx
              subst x
              simp [listGo, isWsp_comma]
          · rw [recipientListGo_elem scan refFuel x r hx]
            cases hscan : scan (x :: r) with
            | none =>
              have hc : (x == bComma) = false := by cases h : x == bComma <;> simp_all
              have hw : isWsp x = false := by cases h : isWsp x <;> simp_all
              simp [listGo, startsWs, hw, hc, hscan]
            | some p =>
              obtain ⟨a, rest⟩ := p
              obtain ⟨hc, hw⟩ := hhead x r a rest hscan
              have hl := hshrink _ _ _ hscan
              have ht := (ih rest.length (by omega) rest rfl).2 fuel refFuel (by omega) (by omega)
              simp only [recipientTail, List.nil_append] at ht
              simp [listGo, startsWs, hw, hc, hscan, ht, recipientTail]
              split <;> split <;> simp_all

theorem listGo_recipient {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (s : Bytes) :
    listGo scan false (s.length + 1) true true true s = recipientList scan s := by
  exact (listGo_recipient_states scan hshrink hhead s).1 _ _ true (by omega) (by omega)

private theorem listGo_sender_states {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (hnil : scan [] = none) (s : Bytes) :
    (∀ fuel refFuel first, s.length < fuel → s.length < refFuel →
      listGo scan true fuel first true true s =
        if s.isEmpty && first then some [] else senderListGo scan refFuel s) ∧
    (∀ fuel refFuel a, s.length < fuel → s.length ≤ refFuel →
      (listGo scan true fuel false false true s).map (a :: ·) = senderTail scan refFuel a s) := by
  induction hn : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    simp only [← hn]
    constructor
    · intro fuel refFuel first hf hr
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases refFuel with
        | zero => omega
        | succ refFuel =>
          cases s with
          | nil => simp [listGo, senderListGo, startsWs, hnil]
          | cons x r =>
            simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false]
            rw [senderListGo_succ]
            by_cases hx : (x == bComma || isWsp x) = true
            · have hscan : scan (x :: r) = none := by
                cases hs : scan (x :: r) with
                | none => rfl
                | some p =>
                  obtain ⟨a, rest⟩ := p
                  obtain ⟨hc, hw⟩ := hhead x r a rest hs
                  simp [hc, hw] at hx
              by_cases hw : isWsp x = true
              · cases hd : (x :: r).dropWhile isWsp <;>
                  simp [listGo, startsWs, hw, hd, hscan]
              · have hc : x = bComma := by simpa [hw] using hx
                subst x
                simp [listGo, isWsp_comma, hscan]
            · have hc : (x == bComma) = false := by cases h : x == bComma <;> simp_all
              have hw : isWsp x = false := by cases h : isWsp x <;> simp_all
              cases hscan : scan (x :: r) with
              | none => simp [listGo, startsWs, hw, hc, hscan]
              | some p =>
                obtain ⟨a, rest⟩ := p
                have hl := hshrink _ _ _ hscan
                have ht := (ih rest.length (by omega) rest rfl).2 fuel refFuel a
                  (by omega) (by omega)
                simp [listGo, startsWs, hw, hc, hscan, ht]
    · intro fuel refFuel a hf hr
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases hd : s.dropWhile isWsp with
        | nil => simp [listGo, senderTail, hd, startsWs_empty_drop s hd]
        | cons x r =>
          have hlen : r.length < s.length := by
            have := dropWhile_length_le isWsp s
            rw [hd] at this
            simp only [List.length_cons] at this
            omega
          have hdrop := dropWhile_length_le isWsp r
          have heq := (ih (r.dropWhile isWsp).length (by omega)
            (r.dropWhile isWsp) rfl).1 fuel refFuel false (by omega) (by omega)
          simp only [Bool.and_false, Bool.false_eq_true, ite_false] at heq
          simp [listGo, senderTail, hd, listGo_after_comma, heq]
          split <;> rfl

theorem listGo_sender {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (hnil : scan [] = none)
    (s : Bytes) :
    listGo scan true (s.length + 1) true true true s = senderList scan s := by
  simpa only [Bool.and_true, senderList] using
    (listGo_sender_states scan hshrink hhead hnil s).1 _ _ true (by omega) (by omega)

#print axioms listGo_recipient
#print axioms listGo_sender

end Http1Bridge.Field
