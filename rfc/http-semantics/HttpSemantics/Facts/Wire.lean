import HttpSemantics.Spec.Part

section

/-! # What the contract generates, it receives with the same meaning

* Lists (RFC 9110 5.6.1): every list a sender may generate (`SendList`) is
  received as the same elements (`ReceiveList`), by any recipient that ignores
  at least one empty element when the list is empty (`send_list_received`).
* Quoted strings (RFC 9110 5.6.4): a quoted-string has one meaning
  (`quoted_unique`); every value of quotable octets has a quoted-string that
  means it (`quoted_escape`).
* Decimal numerals (RFC 9110 8.6): every number has a numeral the contract
  reads as exactly that number, however large (`decimal_numeral`).
-/

namespace HttpSemantics.Properties

open HttpSemantics

/-! ## Lists -/

theorem sendTail_received {element : Language} {raw : Bytes} {items : List Bytes}
    (h : SendListTail element raw items) : ReceiveListTail element raw items 0 := by
  induction h with
  | nil => exact .nil
  | @cons before after item raw items hb ha hne he _ ih =>
    have := ReceiveListTail.cons (value := some item) hb ha (Or.inr ⟨hne, he, rfl⟩) ih
    simpa using this

/-- RFC 9110 5.6.1: a generated list is received as the same elements. The
empty list is one empty element to a recipient, so it needs a limit of at
least one empty element (RFC 9110 5.6.1.2: "A recipient MUST parse and ignore
a reasonable number of empty list elements"). -/
theorem send_list_received {element : Language} {minimum : Nat} {maximum : Option Nat}
    {emptyLimit : Nat} {raw : Bytes} {items : List Bytes}
    (h : SendList element minimum maximum raw items) (hl : items = [] → 1 ≤ emptyLimit) :
    ReceiveList element minimum maximum emptyLimit raw items := by
  obtain ⟨hmin, hmax, ⟨rfl, rfl⟩ | ⟨item, tail, rest, rfl, rfl, hne, he, ht⟩⟩ := h
  · exact ⟨hmin, hmax, [], [], none, [], 0, rfl, Or.inl ⟨rfl, rfl⟩, .nil, rfl, by simpa using hl rfl⟩
  · exact ⟨hmin, hmax, item, tail, some item, rest, 0, rfl, Or.inr ⟨hne, he, rfl⟩,
      sendTail_received ht, rfl, by simp⟩

/-! ## Quoted strings -/

theorem backslash_not_qdtext : qdtext (Wire.byte 92) = false := by decide

theorem quotedBody_unique {raw v v' : Bytes} (h : QuotedBody raw v) (h' : QuotedBody raw v') :
    v = v' := by
  induction h generalizing v' with
  | nil => cases h'; rfl
  | @plain b raw value hq _ ih =>
    cases h' with
    | plain _ h2 => rw [ih h2]
    | pair _ h2 => rw [backslash_not_qdtext] at hq; cases hq
  | @pair b raw value _ _ ih =>
    cases h' with
    | plain hq _ => rw [backslash_not_qdtext] at hq; cases hq
    | pair _ h2 => rw [ih h2]

/-- RFC 9110 5.6.4: a quoted-string has one meaning. -/
theorem quoted_unique {raw v v' : Bytes} (h : Quoted raw v) (h' : Quoted raw v') : v = v' := by
  obtain ⟨body, rfl, hb⟩ := h
  obtain ⟨body', he, hb'⟩ := h'
  simp only [List.cons.injEq, true_and] at he
  have : body = body' := List.append_cancel_right he
  subst this
  exact quotedBody_unique hb hb'

/-- The octets of a value inside a quoted-string: DQUOTE and backslash as a
quoted-pair, everything else as itself. -/
def escape : Bytes → Bytes
  | [] => []
  | b :: bs => (if b.val = 34 ∨ b.val = 92 then [Wire.byte 92, b] else [b]) ++ escape bs

theorem qdtext_of_pairChar {b : Byte} (h : quotedPairChar b = true) (h34 : b.val ≠ 34)
    (h92 : b.val ≠ 92) : qdtext b = true := by
  simp only [quotedPairChar, fieldVchar, wsp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  simp only [qdtext, wsp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- RFC 9110 5.6.4: a value whose octets may stand in a quoted-pair has a
quoted-string that means it. -/
theorem quoted_escape (v : Bytes) (h : ∀ b ∈ v, quotedPairChar b = true) :
    Quoted (Wire.byte 34 :: (escape v ++ [Wire.byte 34])) v := by
  refine ⟨escape v, rfl, ?_⟩
  induction v with
  | nil => exact .nil
  | cons b bs ih =>
    have hb := h b (by simp)
    have hbs := ih (fun x hx => h x (by simp [hx]))
    unfold escape
    split
    next hq => exact .pair hb hbs
    next hq =>
      simp only [not_or] at hq
      exact .plain (qdtext_of_pairChar hb hq.1 hq.2) hbs

/-! ## Decimal numerals -/

/-- The decimal numeral of a number, most significant digit first. -/
def numeral (n : Nat) : Bytes :=
  if n < 10 then [Wire.byte (48 + n)] else numeral (n / 10) ++ [Wire.byte (48 + n % 10)]
termination_by n
decreasing_by omega

theorem numeral_digits (n : Nat) : (numeral n).all digit = true ∧ numeral n ≠ [] ∧
    (numeral n).foldl (fun k b => 10 * k + (b.val - 48)) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [numeral]
    split
    next hlt =>
      refine ⟨?_, by simp, ?_⟩
      · simp [digit, Wire.byte_val]
        omega
      · simp [Wire.byte_val]
        omega
    next hge =>
      obtain ⟨hd, _, hv⟩ := ih (n / 10) (by omega)
      refine ⟨?_, by simp, ?_⟩
      · simp only [List.all_append, hd, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
        simp [digit, Wire.byte_val]
        omega
      · rw [List.foldl_append, hv]
        simp [Wire.byte_val]
        omega

/-- RFC 9110 8.6: every number has a numeral read as exactly that number:
"a recipient MUST anticipate potentially large decimal numerals and prevent
parsing errors due to integer conversion overflows or precision loss due to
integer conversion". -/
theorem decimal_numeral (n : Nat) : decimal (numeral n) = some n := by
  obtain ⟨hd, hne, hv⟩ := numeral_digits n
  unfold decimal
  have : (!(numeral n).isEmpty && (numeral n).all digit) = true := by
    simp [hd, hne]
  split
  next => rw [hv]
  next hn => exact absurd this hn

end HttpSemantics.Properties

end
