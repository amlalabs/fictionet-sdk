import HttpSemantics.Spec.Part

section

/-! # A received list has one meaning

RFC 9110 5.6.1.2: a recipient accepts `[ element ] *( OWS "," OWS [ element ] )`
(`ReceiveList`, `ReceiveListTail`). When no element contains a comma or starts
or ends with whitespace (`PlainElements`), the elements a recipient reads are
fixed by the octets: the parts between commas, each trimmed, the empty ones
dropped (`receiveList_parts`). So a list has one meaning (`receiveList_unique`),
for every recipient, whatever number of empty elements it accepts.

Without that premise the list syntax alone does not fix the elements: an
element language that allows a comma reads `a,b` as one element or as two
(`comma_two_readings`), and one that allows trailing whitespace reads `a ,b`
with the element `a ` or `a` (`whitespace_two_readings`). The element grammars
of RFC 9110 lists differ here: a token never contains a comma or whitespace,
but a quoted-string may contain both.
-/

namespace HttpSemantics.Properties

open HttpSemantics

/-- Elements that contain no comma and neither start nor end with whitespace. -/
def PlainElements (element : Language) : Prop :=
  ∀ x, x ≠ [] → element x →
    Wire.byte 44 ∉ x ∧ (∀ b, x.head? = some b → wsp b = false) ∧
      (∀ b, x.getLast? = some b → wsp b = false)

/-- The parts of a value between commas, each without the whitespace around it,
the empty ones dropped. -/
def listItems (raw : Bytes) : List Bytes :=
  ((raw.splitOn (Wire.byte 44)).map trim).filter (fun q => !q.isEmpty)

theorem comma_not_wsp : wsp (Wire.byte 44) = false := by decide

theorem ows_noComma {w : Bytes} (h : ows w = true) : Wire.byte 44 ∉ w := by
  intro hm
  have := List.all_eq_true.mp h _ hm
  rw [comma_not_wsp] at this
  cases this

theorem splitOn_noComma {a : Bytes} (h : Wire.byte 44 ∉ a) : a.splitOn (Wire.byte 44) = [a] := by
  have := List.splitOn_intercalate (ls := [a]) (Wire.byte 44) (by simpa using h) (by simp)
  simpa using this

theorem splitOn_comma {a : Bytes} (b : Bytes) (h : Wire.byte 44 ∉ a) :
    (a ++ Wire.byte 44 :: b).splitOn (Wire.byte 44) = a :: b.splitOn (Wire.byte 44) := by
  unfold List.splitOn
  rw [List.splitOnP_append_cons a b (by simp)]
  have := splitOn_noComma h
  unfold List.splitOn at this
  rw [this]
  rfl

theorem dropWhile_all {w : Bytes} (t : Bytes) (h : w.all wsp = true) :
    (w ++ t).dropWhile wsp = t.dropWhile wsp := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

theorem dropWhile_head {t : Bytes} (h : ∀ b, t.head? = some b → wsp b = false) :
    t.dropWhile wsp = t := by
  cases t with
  | nil => rfl
  | cons y r =>
    have := h y rfl
    simp [this]

/-- A segment `w2 ++ x ++ w1` with whitespace around an element, or around
nothing, trims to the element. -/
theorem trim_seg {w2 x w1 : Bytes} (h2 : ows w2 = true) (h1 : ows w1 = true)
    (hx : x = [] ∨ ((∀ b, x.head? = some b → wsp b = false) ∧
      (∀ b, x.getLast? = some b → wsp b = false))) :
    trim (w2 ++ x ++ w1) = x := by
  unfold trim
  rw [List.append_assoc, dropWhile_all _ h2]
  have hnil : (w1.dropWhile wsp).reverse.dropWhile wsp = [] := by
    rw [(by simpa using dropWhile_all [] h1 : w1.dropWhile wsp = [])]
    rfl
  rcases hx with rfl | ⟨hl, hr⟩
  · rw [List.nil_append, hnil]
    rfl
  · cases x with
    | nil => rw [List.nil_append, hnil]; rfl
    | cons y r =>
      rw [dropWhile_head (t := y :: r ++ w1) (fun b hb => hl b (by simpa using hb))]
      rw [List.reverse_append, dropWhile_all _ (by rw [ows, List.all_reverse] at *; exact h1)]
      rw [dropWhile_head (t := (y :: r).reverse) ?_, List.reverse_reverse]
      intro b hb
      exact hr b (by rw [List.getLast?_eq_head?_reverse]; exact hb)

theorem elem_shape {element : Language} (hp : PlainElements element) {x : Bytes}
    {value : Option Bytes} (h : ListElement element x value) :
    Wire.byte 44 ∉ x ∧ (x = [] ∨ ((∀ b, x.head? = some b → wsp b = false) ∧
      (∀ b, x.getLast? = some b → wsp b = false))) ∧
      value.toList = [x].filter (fun q => !q.isEmpty) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
  · exact ⟨by simp, Or.inl rfl, rfl⟩
  · obtain ⟨hc, hl, hr⟩ := hp x hne hx
    refine ⟨hc, Or.inr ⟨hl, hr⟩, ?_⟩
    cases x with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl

/-- One segment: whitespace, an element or nothing, then the rest of the list. -/
theorem seg_items {element : Language} (hp : PlainElements element) {w2 x rest : Bytes}
    {value : Option Bytes} {items : List Bytes} (h2 : ows w2 = true)
    (hx : ListElement element x value)
    (hrest : (rest = [] ∧ items = []) ∨
      ∃ w1 t, rest = w1 ++ Wire.byte 44 :: t ∧ ows w1 = true ∧ items = listItems t) :
    value.toList ++ items = listItems (w2 ++ x ++ rest) := by
  obtain ⟨hc, hshape, hv⟩ := elem_shape hp hx
  rcases hrest with ⟨rfl, rfl⟩ | ⟨w1, t, rfl, hw1, rfl⟩
  · have hnc : Wire.byte 44 ∉ w2 ++ x := by simp [ows_noComma h2, hc]
    have ht : trim (w2 ++ x) = x := by simpa using trim_seg h2 (w1 := []) rfl hshape
    unfold listItems
    rw [List.append_nil, List.append_nil, splitOn_noComma hnc, List.map_singleton, ht, hv]
  · have hnc : Wire.byte 44 ∉ w2 ++ x ++ w1 := by simp [ows_noComma h2, hc, ows_noComma hw1]
    have e1 : w2 ++ x ++ (w1 ++ Wire.byte 44 :: t) = (w2 ++ x ++ w1) ++ Wire.byte 44 :: t := by simp
    unfold listItems
    rw [e1, splitOn_comma t hnc, List.map_cons, trim_seg h2 hw1 hshape, hv]
    cases x <;> rfl

theorem tail_items {element : Language} (hp : PlainElements element) {r : Bytes}
    {items : List Bytes} {k : Nat} (h : ReceiveListTail element r items k) :
    (r = [] ∧ items = []) ∨
      ∃ w1 t, r = w1 ++ Wire.byte 44 :: t ∧ ows w1 = true ∧ items = listItems t := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons before after item raw value items empties hb ha hx _ ih =>
    exact Or.inr ⟨before, after ++ item ++ raw, by simp, hb, seg_items hp ha hx ih⟩

/-- RFC 9110 5.6.1.2: with elements that contain no comma and neither start
nor end with whitespace, the elements a recipient reads are the trimmed,
non-empty parts between commas. -/
theorem receiveList_parts {element : Language} (hp : PlainElements element) {minimum : Nat}
    {maximum : Option Nat} {emptyLimit : Nat} {raw : Bytes} {items : List Bytes}
    (h : ReceiveList element minimum maximum emptyLimit raw items) : items = listItems raw := by
  obtain ⟨_, _, x, tail, value, rest, empties, rfl, hx, ht, rfl, _⟩ := h
  simpa using seg_items hp (w2 := []) rfl hx (tail_items hp ht)

/-- RFC 9110 5.6.1.2: such a list has one meaning, whatever number of empty
elements each recipient accepts. -/
theorem receiveList_unique {element : Language} (hp : PlainElements element) {minimum : Nat}
    {maximum : Option Nat} {emptyLimit emptyLimit' : Nat} {raw : Bytes} {items items' : List Bytes}
    (h : ReceiveList element minimum maximum emptyLimit raw items)
    (h' : ReceiveList element minimum maximum emptyLimit' raw items') : items = items' :=
  (receiveList_parts hp h).trans (receiveList_parts hp h').symm

def bA : Byte := Wire.byte 97
def bB : Byte := Wire.byte 98

/-! ## Token lists meet the premise -/

theorem tchar_plain {b : Byte} (h : tchar b = true) : b ≠ Wire.byte 44 ∧ wsp b = false := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact absurd h (by decide +kernel)
  · unfold wsp
    cases h32 : (b.val == 32) with
    | true =>
      have : b = Wire.byte 32 := by rw [← Wire.byte_val_self b, beq_iff_eq.mp h32]
      subst this
      exact absurd h (by decide +kernel)
    | false =>
      cases h9 : (b.val == 9) with
      | true =>
        have : b = Wire.byte 9 := by rw [← Wire.byte_val_self b, beq_iff_eq.mp h9]
        subst this
        exact absurd h (by decide +kernel)
      | false => rfl

/-- Tokens (RFC 9110 5.6.2) contain no comma and no whitespace. -/
theorem plain_tokens : PlainElements (fun x => fieldName x = true) := by
  intro x _ hx
  unfold fieldName at hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hx
  have hall := List.all_eq_true.mp hx.2
  refine ⟨fun hm => (tchar_plain (hall _ hm)).1 rfl, ?_, ?_⟩
  · intro b hb
    exact (tchar_plain (hall b (List.mem_of_head? hb))).2
  · intro b hb
    exact (tchar_plain (hall b (List.mem_of_getLast? hb))).2

/-- The premise holds: tokens, and a token list `a, b` that a recipient reads. -/
theorem receiveList_unique_premise :
    PlainElements (fun x => fieldName x = true) ∧
      ReceiveList (fun x => fieldName x = true) 0 none 0 [bA, Wire.byte 44, Wire.byte 32, bB]
        [[bA], [bB]] := by
  refine ⟨plain_tokens, by simp, by simp, [bA], [Wire.byte 44, Wire.byte 32, bB], some _, [[bB]], 0,
    rfl, Or.inr ⟨by simp, by decide +kernel, rfl⟩, ?_, rfl, by simp⟩
  simpa using ReceiveListTail.cons (element := fun x => fieldName x = true) (before := [])
    (after := [Wire.byte 32]) (item := [bB]) (raw := []) (value := some [bB]) (items := [])
    (empties := 0) rfl (by decide) (Or.inr ⟨by simp, by decide +kernel, rfl⟩) .nil

/-! ## The premise is needed -/

/-- An element language that allows a comma reads `a,b` two ways. -/
theorem comma_two_readings :
    ReceiveList (fun x => x ≠ []) 0 none 0 [bA, Wire.byte 44, bB] [[bA, Wire.byte 44, bB]] ∧
      ReceiveList (fun x => x ≠ []) 0 none 0 [bA, Wire.byte 44, bB] [[bA], [bB]] ∧
      [[bA, Wire.byte 44, bB]] ≠ [[bA], [bB]] := by
  refine ⟨⟨by simp, by simp, [bA, Wire.byte 44, bB], [], some _, [], 0, by simp,
      Or.inr ⟨by simp, by simp, rfl⟩, .nil, rfl, by simp⟩,
    ⟨by simp, by simp, [bA], [Wire.byte 44, bB], some _, [[bB]], 0, rfl,
      Or.inr ⟨by simp, by simp, rfl⟩, ?_, rfl, by simp⟩, by simp⟩
  have := ReceiveListTail.cons (element := fun x => x ≠ []) (before := []) (after := [])
    (item := [bB]) (raw := []) (value := some [bB]) (items := []) (empties := 0) rfl rfl
    (Or.inr ⟨by simp, by simp, rfl⟩) .nil
  simpa using this

/-- An element language that allows trailing whitespace reads `a ,b` with the
element `a ` or `a`. -/
theorem whitespace_two_readings :
    let element : Language := fun x => x = [bA, Wire.byte 32] ∨ x = [bA] ∨ x = [bB]
    ReceiveList element 0 none 0 [bA, Wire.byte 32, Wire.byte 44, bB] [[bA, Wire.byte 32], [bB]] ∧
      ReceiveList element 0 none 0 [bA, Wire.byte 32, Wire.byte 44, bB] [[bA], [bB]] ∧
      [[bA, Wire.byte 32], [bB]] ≠ [[bA], [bB]] := by
  intro element
  have hb : ReceiveListTail element ([] ++ [Wire.byte 44] ++ [] ++ [bB] ++ []) [[bB]] 0 := by
    simpa using ReceiveListTail.cons (element := element) (before := []) (after := []) (item := [bB])
      (raw := []) (value := some [bB]) (items := []) (empties := 0) rfl rfl
      (Or.inr ⟨by simp, Or.inr (Or.inr rfl), rfl⟩) .nil
  have hb' : ReceiveListTail element ([Wire.byte 32] ++ [Wire.byte 44] ++ [] ++ [bB] ++ []) [[bB]] 0 := by
    simpa using ReceiveListTail.cons (element := element) (before := [Wire.byte 32]) (after := [])
      (item := [bB]) (raw := []) (value := some [bB]) (items := []) (empties := 0)
      (by decide) rfl (Or.inr ⟨by simp, Or.inr (Or.inr rfl), rfl⟩) .nil
  refine ⟨⟨by simp, by simp, [bA, Wire.byte 32], _, some _, [[bB]], 0, ?_,
      Or.inr ⟨by simp, Or.inl rfl, rfl⟩, hb, rfl, by simp⟩,
    ⟨by simp, by simp, [bA], _, some _, [[bB]], 0, ?_,
      Or.inr ⟨by simp, Or.inr (Or.inl rfl), rfl⟩, hb', rfl, by simp⟩, ?_⟩
  · simp
  · simp
  · decide

end HttpSemantics.Properties

end
