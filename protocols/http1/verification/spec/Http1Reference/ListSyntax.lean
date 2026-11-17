import Http1Reference.Token

/-!
# The list syntax `#element` (RFC 9110 5.6.1)

One parser for every list-based field, given a scanner that reads one element at
the front. A recipient accepts and skips empty elements (5.6.1.2); a sender
generates none (5.6.1.1). One forward pass: an element, optional whitespace, a
comma, optional whitespace, and again.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- `[ element ] *( OWS "," OWS [ element ] )` from an element position. The fuel
is one more than the octets left; each round consumes a comma. -/
def recipientListGo {α : Type} (scan : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | 0, _ => none
  | fuel + 1, s =>
    let elem : Option (List α × Bytes) :=
      match s with
      | [] => some ([], [])
      | x :: _ =>
        if x == bComma || isWsp x then some ([], s)
        else (scan s).map (fun p => ([p.1], p.2))
    match elem with
    | none => none
    | some (e, rest) =>
      match rest.dropWhile isWsp with
      | [] => if rest.isEmpty then some e else none
      | y :: r =>
        if y == bComma then (recipientListGo scan fuel (r.dropWhile isWsp)).map (e ++ ·)
        else none

/-- `#element` as a recipient reads it: the non-empty elements in order. -/
def recipientList {α : Type} (scan : Bytes → Option (α × Bytes)) (s : Bytes) : Option (List α) :=
  recipientListGo scan (s.length + 1) s

/-- `element *( OWS "," OWS element )` from an element position. -/
def senderListGo {α : Type} (scan : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | 0, _ => none
  | fuel + 1, s =>
    match scan s with
    | none => none
    | some (a, rest) =>
      match rest.dropWhile isWsp with
      | [] => if rest.isEmpty then some [a] else none
      | y :: r =>
        if y == bComma then (senderListGo scan fuel (r.dropWhile isWsp)).map (a :: ·)
        else none

/-- `#element` as a sender generates it: `[ 1#element ]`, no empty elements. -/
def senderList {α : Type} (scan : Bytes → Option (α × Bytes)) (s : Bytes) : Option (List α) :=
  if s.isEmpty then some [] else senderListGo scan (s.length + 1) s

/-- What the list parsers need of a scanner for elements read by the relation `R`
(`R raw a`: the octets `raw` are an element with value `a`): what it returns is
an element at the front with its value; an element followed by the end, or by
optional whitespace and a comma, is returned whole; no element starts with
a comma or whitespace; and no element is empty (the sender list syntax has no
empty elements, RFC 9110 5.6.1.1, so the relation must not supply one). -/
structure ElemScan {α : Type} (R : Bytes → α → Prop) (scan : Bytes → Option (α × Bytes)) :
    Prop where
  sound : ∀ s a rest, scan s = some (a, rest) → ∃ raw, s = raw ++ rest ∧ R raw a ∧ raw ≠ []
  complete : ∀ raw a rest, R raw a → raw ≠ [] →
    (rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) → scan (raw ++ rest) = some (a, rest)
  head : ∀ x r a, R (x :: r) a → x ≠ bComma ∧ isWsp x = false
  nonempty : ∀ a, ¬ R [] a

/-! ## What follows an element -/

/-- What follows an element in a list starts with a comma or whitespace. -/
theorem sep_head {rest : Bytes} (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → x = bComma ∨ isWsp x = true := by
  intro x r hx
  rcases h with rfl | ⟨w, r', hw, rfl⟩
  · cases hx
  · cases w with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hx
      exact .inl hx.1.symm
    | cons c w' =>
      simp only [List.cons_append, List.cons.injEq] at hx
      have hc := (ows_iff _).mp hw
      simp only [List.all_cons, Bool.and_eq_true] at hc
      exact .inr (hx.1 ▸ hc.1)

/-- What follows an element in a list does not start with a tchar. -/
theorem sep_not_tchar {rest : Bytes} (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → isTchar x = false := by
  intro x r hx
  rcases sep_head h x r hx with rfl | hw
  · decide
  · exact isWsp_not_tchar x hw

theorem recipientTail_sep {p : Lang} {rest : Bytes} {es : List Bytes}
    (h : RecipientListTail p rest es) : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r := by
  cases h with
  | nil => exact .inl rfl
  | @cons w1 w2 x rest _ _ hw1 _ _ _ => exact .inr ⟨w1, w2 ++ x ++ rest, hw1, by simp⟩

theorem senderTail_sep {p : Lang} {rest : Bytes} {es : List Bytes}
    (h : SenderListTail p rest es) : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r := by
  cases h with
  | nil => exact .inl rfl
  | @cons w1 w2 x rest _ hw1 _ _ _ => exact .inr ⟨w1, w2 ++ x ++ rest, hw1, by simp⟩

theorem ows_nil : OWS [] := (ows_iff []).mpr rfl

theorem ows_takeWhile (s : Bytes) : OWS (s.takeWhile isWsp) :=
  (ows_iff _).mpr (takeWhile_all isWsp s)

/-- Octets whose first non-whitespace octet is `y`, split at `y` and at the end of
the whitespace after it. -/
theorem split_at_sep {s r : Bytes} {y : Byte} (hd : s.dropWhile isWsp = y :: r) :
    s = s.takeWhile isWsp ++ [y] ++ r.takeWhile isWsp ++ r.dropWhile isWsp := by
  have h1 := (List.takeWhile_append_dropWhile (p := isWsp) (l := s)).symm
  have h2 := (List.takeWhile_append_dropWhile (p := isWsp) (l := r)).symm
  rw [hd] at h1
  rw [List.append_assoc, ← h2]
  simpa using h1

theorem dropWhile_sep_length {s r : Bytes} {y : Byte} (hd : s.dropWhile isWsp = y :: r) :
    (r.dropWhile isWsp).length < s.length := by
  have h := congrArg List.length (split_at_sep hd)
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  omega

/-- Dropping whitespace before `w1 y w2 x rest`, for a separator `y` that is not
whitespace, stops at `y`, and dropping it after `y` stops where it would in
`x rest`. -/
theorem dropWhile_sep (y : Byte) (hy : isWsp y = false) (w1 w2 x rest : Bytes)
    (h1 : OWS w1) (h2 : OWS w2) :
    (w1 ++ [y] ++ w2 ++ x ++ rest).dropWhile isWsp = y :: (w2 ++ (x ++ rest)) ∧
      (w2 ++ (x ++ rest)).dropWhile isWsp = (x ++ rest).dropWhile isWsp := by
  refine ⟨?_, dropWhile_append_all isWsp _ w2 ((ows_iff _).mp h2)⟩
  rw [show w1 ++ [y] ++ w2 ++ x ++ rest = w1 ++ y :: (w2 ++ (x ++ rest)) by simp,
    dropWhile_append_all isWsp _ w1 ((ows_iff _).mp h1)]
  simp [hy]

theorem isWsp_comma : isWsp bComma = false := by decide

/-! ## The recipient list -/

/-- What the recipient parser does after an element. -/
def recipientTail {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) (e : List α)
    (rest : Bytes) : Option (List α) :=
  match rest.dropWhile isWsp with
  | [] => if rest.isEmpty then some e else none
  | y :: r =>
    if y == bComma then (recipientListGo scan fuel (r.dropWhile isWsp)).map (e ++ ·)
    else none

theorem recipientListGo_nil {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) :
    recipientListGo scan (fuel + 1) [] = recipientTail scan fuel [] [] := rfl

theorem recipientListGo_empty {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (x : Byte) (t : Bytes) (hx : (x == bComma || isWsp x) = true) :
    recipientListGo scan (fuel + 1) (x :: t) = recipientTail scan fuel [] (x :: t) := by
  simp only [recipientListGo, hx, ite_true]
  rfl

theorem recipientListGo_elem {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (x : Byte) (t : Bytes) (hx : ¬ (x == bComma || isWsp x) = true) :
    recipientListGo scan (fuel + 1) (x :: t) =
      match scan (x :: t) with
      | none => none
      | some (a, rest) => recipientTail scan fuel [a] rest := by
  simp only [recipientListGo, hx]
  cases scan (x :: t) with
  | none => rfl
  | some p => rfl

/-- A recipient list with the whitespace at its front dropped is the same list. -/
theorem recipientList_dropWhile {p : Lang} (hhead : ∀ x r, p (x :: r) → isWsp x = false)
    {s : Bytes} {es : List Bytes} (h : RecipientList p s es) :
    RecipientList p (s.dropWhile isWsp) es := by
  obtain ⟨x, rest, eo, es', rfl, hopt, hT, rfl⟩ := h
  rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
  · rw [List.nil_append]
    cases hT with
    | nil => exact ⟨[], [], none, [], rfl, .inl ⟨rfl, rfl⟩, .nil, rfl⟩
    | @cons w1 w2 x' rest' e' es'' hw1 hw2 hopt' hT' =>
      have hd : (w1 ++ [bComma] ++ w2 ++ x' ++ rest').dropWhile isWsp =
          [] ++ [bComma] ++ w2 ++ x' ++ rest' := by
        rw [(dropWhile_sep bComma isWsp_comma w1 w2 x' rest' hw1 hw2).1]
        simp
      rw [hd]
      exact ⟨[], _, none, _, rfl, .inl ⟨rfl, rfl⟩, .cons ows_nil hw2 hopt' hT', rfl⟩
  · cases x with
    | nil => exact absurd rfl hne
    | cons c x' =>
      have hd : ((c :: x') ++ rest).dropWhile isWsp = (c :: x') ++ rest := by
        simp [hhead c _ hp]
      rw [hd]
      exact ⟨c :: x', rest, _, _, rfl, .inr ⟨hne, hp, rfl⟩, hT, rfl⟩

theorem recipientTail_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) (fuel : Nat)
    (ih : ∀ s, s.length < fuel → ∀ as, recipientListGo scan fuel s = some as ↔
      ∃ raws, RecipientList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as)
    (e : List α) (rest : Bytes) (as : List α) (hl : rest.length ≤ fuel) :
    recipientTail scan fuel e rest = some as ↔
      ∃ as' raws, as = e ++ as' ∧ RecipientListTail (fun r => ∃ a, R r a) rest raws ∧
        Each2 R raws as' := by
  constructor
  · intro hgo
    unfold recipientTail at hgo
    split at hgo
    · split at hgo
      · rename_i hrest
        cases rest with
        | nil =>
          cases hgo
          exact ⟨[], [], by simp, .nil, .nil⟩
        | cons _ _ => simp at hrest
      · cases hgo
    · rename_i y r hd
      split at hgo
      · rename_i hy
        have hy' : y = bComma := by simpa using hy
        subst hy'
        cases hg : recipientListGo scan fuel (r.dropWhile isWsp) with
        | none => simp [hg] at hgo
        | some as' =>
          simp only [hg, Option.map_some, Option.some.injEq] at hgo
          have hlen := dropWhile_sep_length hd
          obtain ⟨raws, ⟨x, rest2, eo, es', hs, hopt, hT, rfl⟩, hE⟩ :=
            (ih _ (by omega) as').mp hg
          refine ⟨as', _, hgo.symm, ?_, hE⟩
          have hsplit := split_at_sep hd
          rw [hs, ← List.append_assoc] at hsplit
          rw [hsplit]
          exact .cons (ows_takeWhile rest) (ows_takeWhile r) hopt hT
      · cases hgo
  · rintro ⟨as', raws, rfl, hT, hE⟩
    cases hT with
    | nil =>
      cases hE
      simp [recipientTail]
    | @cons w1 w2 x rest2 eo es hw1 hw2 hopt hT' =>
      obtain ⟨hd1, hd2⟩ := dropWhile_sep bComma isWsp_comma w1 w2 x rest2 hw1 hw2
      have hRL : RecipientList (fun r => ∃ a, R r a) ((x ++ rest2).dropWhile isWsp)
          (eo.toList ++ es) :=
        recipientList_dropWhile (fun c r ⟨a, hR⟩ => (h.head c r a hR).2)
          ⟨x, rest2, eo, es, rfl, hopt, hT', rfl⟩
      have hlen : ((x ++ rest2).dropWhile isWsp).length < fuel := by
        have h1 := dropWhile_length_le isWsp (x ++ rest2)
        simp only [List.length_append, List.length_cons, List.length_nil] at hl h1 ⊢
        omega
      have hg := (ih _ hlen as').mpr ⟨_, hRL, hE⟩
      rw [recipientTail, hd1]
      simp only [beq_self_eq_true, ite_true, hd2, hg, Option.map_some]

theorem recipientListGo_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) : ∀ (fuel : Nat) (s : Bytes), s.length < fuel → ∀ as : List α,
      recipientListGo scan fuel s = some as ↔
        ∃ raws, RecipientList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  intro fuel
  induction fuel with
  | zero => intro s hl; omega
  | succ fuel ih =>
    intro s hl as
    cases s with
    | nil =>
      rw [recipientListGo_nil, recipientTail_iff h fuel ih [] [] as (by simp)]
      constructor
      · rintro ⟨as', raws, rfl, hT, hE⟩
        exact ⟨raws, ⟨[], [], none, raws, rfl, .inl ⟨rfl, rfl⟩, hT, rfl⟩, hE⟩
      · rintro ⟨raws, ⟨x, rest, eo, es', hs, hopt, hT, rfl⟩, hE⟩
        obtain ⟨rfl, rfl⟩ : x = [] ∧ rest = [] := by simpa using hs.symm
        rcases hopt with ⟨_, rfl⟩ | ⟨hne, _⟩
        · exact ⟨as, es', rfl, hT, hE⟩
        · exact absurd rfl hne
    | cons x t =>
      have hl' : (x :: t).length ≤ fuel := by
        simp only [List.length_cons] at hl ⊢
        omega
      by_cases hx : (x == bComma || isWsp x) = true
      · rw [recipientListGo_empty scan fuel x t hx, recipientTail_iff h fuel ih [] _ as hl']
        constructor
        · rintro ⟨as', raws, rfl, hT, hE⟩
          exact ⟨raws, ⟨[], x :: t, none, raws, rfl, .inl ⟨rfl, rfl⟩, hT, rfl⟩, hE⟩
        · rintro ⟨raws, ⟨x', rest, eo, es', hs, hopt, hT, rfl⟩, hE⟩
          rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, ⟨a, hR⟩, _⟩
          · rw [List.nil_append] at hs
            exact ⟨as, es', rfl, hs ▸ hT, hE⟩
          · cases x' with
            | nil => exact absurd rfl hne
            | cons c x'' =>
              simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨hc1, hc2⟩ := h.head c x'' a hR
              rw [← hs.1] at hc1 hc2
              simp [hc1, hc2] at hx
      · rw [recipientListGo_elem scan fuel x t hx]
        constructor
        · intro hgo
          cases hsc : scan (x :: t) with
          | none => simp [hsc] at hgo
          | some p =>
            obtain ⟨a, rest⟩ := p
            simp only [hsc] at hgo
            obtain ⟨raw, hs, hR, hne⟩ := h.sound _ a rest hsc
            have hlr : rest.length ≤ fuel := by
              have h1 := congrArg List.length hs
              have h2 : 0 < raw.length := List.length_pos_iff.mpr hne
              simp only [List.length_append] at h1
              omega
            obtain ⟨as', raws, rfl, hT, hE⟩ := (recipientTail_iff h fuel ih [a] rest as hlr).mp hgo
            exact ⟨raw :: raws, ⟨raw, rest, some raw, raws, hs, .inr ⟨hne, ⟨a, hR⟩, rfl⟩, hT, rfl⟩,
              .cons hR hE⟩
        · rintro ⟨raws, ⟨x', rest, eo, es', hs, hopt, hT, rfl⟩, hE⟩
          rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, _, rfl⟩
          · rw [List.nil_append] at hs
            rcases sep_head (recipientTail_sep hT) x t hs.symm with hc | hw
            · simp [hc] at hx
            · simp [hw] at hx
          · cases hE with
            | @cons _ a _ as' hR hE' =>
              have hsc := h.complete x' a rest hR hne (recipientTail_sep hT)
              rw [← hs] at hsc
              have hlr : rest.length ≤ fuel := by
                have h1 := congrArg List.length hs
                have h2 : 0 < x'.length := List.length_pos_iff.mpr hne
                simp only [List.length_append] at h1
                omega
              simp only [hsc]
              exact (recipientTail_iff h fuel ih [a] rest _ hlr).mpr ⟨as', es', rfl, hT, hE'⟩

/-- The recipient list parser returns the values of the non-empty elements,
exactly when the octets are a list of such elements (RFC 9110 5.6.1.2). -/
theorem recipientList_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) (s : Bytes) (as : List α) :
    recipientList scan s = some as ↔
      ∃ raws, RecipientList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as :=
  recipientListGo_iff h (s.length + 1) s (Nat.lt_succ_self _) as

/-! ## The sender list -/

/-- What the sender parser does after an element. -/
def senderTail {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) (a : α)
    (rest : Bytes) : Option (List α) :=
  match rest.dropWhile isWsp with
  | [] => if rest.isEmpty then some [a] else none
  | y :: r =>
    if y == bComma then (senderListGo scan fuel (r.dropWhile isWsp)).map (a :: ·)
    else none

theorem senderListGo_succ {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (s : Bytes) :
    senderListGo scan (fuel + 1) s =
      match scan s with
      | none => none
      | some (a, rest) => senderTail scan fuel a rest := by
  rw [senderListGo]
  cases scan s with
  | none => rfl
  | some p => rfl

theorem senderTail_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) (fuel : Nat)
    (ih : ∀ s, s.length < fuel → ∀ as, senderListGo scan fuel s = some as ↔
      ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as)
    (a : α) (rest : Bytes) (as : List α) (hl : rest.length ≤ fuel) :
    senderTail scan fuel a rest = some as ↔
      ∃ as' raws, as = a :: as' ∧ SenderListTail (fun r => ∃ a, R r a) rest raws ∧
        Each2 R raws as' := by
  constructor
  · intro hgo
    unfold senderTail at hgo
    split at hgo
    · split at hgo
      · rename_i hrest
        cases rest with
        | nil =>
          cases hgo
          exact ⟨[], [], rfl, .nil, .nil⟩
        | cons _ _ => simp at hrest
      · cases hgo
    · rename_i y r hd
      split at hgo
      · rename_i hy
        have hy' : y = bComma := by simpa using hy
        subst hy'
        cases hg : senderListGo scan fuel (r.dropWhile isWsp) with
        | none => simp [hg] at hgo
        | some as' =>
          simp only [hg, Option.map_some, Option.some.injEq] at hgo
          have hlen := dropWhile_sep_length hd
          obtain ⟨raws, ⟨x, rest2, es', hs, hp, hT, rfl⟩, hE⟩ := (ih _ (by omega) as').mp hg
          refine ⟨as', _, hgo.symm, ?_, hE⟩
          have hsplit := split_at_sep hd
          rw [hs, ← List.append_assoc] at hsplit
          rw [hsplit]
          exact .cons (ows_takeWhile rest) (ows_takeWhile r) hp hT
      · cases hgo
  · rintro ⟨as', raws, rfl, hT, hE⟩
    cases hT with
    | nil =>
      cases hE
      simp [senderTail]
    | @cons w1 w2 x rest2 es hw1 hw2 hp hT' =>
      obtain ⟨hd1, hd2⟩ := dropWhile_sep bComma isWsp_comma w1 w2 x rest2 hw1 hw2
      obtain ⟨a', hR'⟩ := hp
      cases x with
      | nil => exact absurd hR' (h.nonempty a')
      | cons c x' =>
        have hd3 : ((c :: x') ++ rest2).dropWhile isWsp = (c :: x') ++ rest2 := by
          simp [(h.head c x' a' hR').2]
        have hlen : ((c :: x') ++ rest2).length < fuel := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
          omega
        have hg := (ih _ hlen as').mpr
          ⟨_, ⟨c :: x', rest2, es, rfl, ⟨a', hR'⟩, hT', rfl⟩, hE⟩
        rw [hd3] at hd2
        rw [senderTail, hd1]
        simp only [beq_self_eq_true, ite_true, hd2, hg, Option.map_some]

theorem senderListGo_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) : ∀ (fuel : Nat) (s : Bytes), s.length < fuel → ∀ as : List α,
      senderListGo scan fuel s = some as ↔
        ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  intro fuel
  induction fuel with
  | zero => intro s hl; omega
  | succ fuel ih =>
    intro s hl as
    rw [senderListGo_succ]
    constructor
    · intro hgo
      cases hsc : scan s with
      | none => simp [hsc] at hgo
      | some p =>
        obtain ⟨a, rest⟩ := p
        simp only [hsc] at hgo
        obtain ⟨raw, hs, hR, hne⟩ := h.sound _ a rest hsc
        have hlr : rest.length ≤ fuel := by
          have h1 := congrArg List.length hs
          have h2 : 0 < raw.length := List.length_pos_iff.mpr hne
          simp only [List.length_append] at h1
          omega
        obtain ⟨as', raws, rfl, hT, hE⟩ := (senderTail_iff h fuel ih a rest as hlr).mp hgo
        exact ⟨raw :: raws, ⟨raw, rest, raws, hs, ⟨a, hR⟩, hT, rfl⟩, .cons hR hE⟩
    · rintro ⟨raws, ⟨x, rest, es', rfl, _, hT, rfl⟩, hE⟩
      cases hE with
      | @cons _ a _ as' hR hE' =>
        have hne : x ≠ [] := fun hx => h.nonempty a (hx ▸ hR)
        have hsc := h.complete x a rest hR hne (senderTail_sep hT)
        have hlr : rest.length ≤ fuel := by
          have h2 : 0 < x.length := List.length_pos_iff.mpr hne
          simp only [List.length_append] at hl
          omega
        simp only [hsc]
        exact (senderTail_iff h fuel ih a rest _ hlr).mpr ⟨as', es', rfl, hT, hE'⟩

/-- The sender list parser, likewise (RFC 9110 5.6.1.1). -/
theorem senderList_iff {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) (s : Bytes) (as : List α) :
    senderList scan s = some as ↔
      ∃ raws, SenderList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  cases s with
  | nil =>
    simp only [senderList, List.isEmpty_nil, ite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨[], .inl ⟨rfl, rfl⟩, .nil⟩
    · rintro ⟨raws, hS, hE⟩
      rcases hS with ⟨_, rfl⟩ | ⟨x, rest, es', hs, ⟨a, hR⟩, _, _⟩
      · cases hE
        rfl
      · obtain ⟨rfl, _⟩ : x = [] ∧ rest = [] := by simpa using hs.symm
        exact absurd hR (h.nonempty a)
  | cons x t =>
    have hgo := senderListGo_iff h ((x :: t).length + 1) (x :: t) (Nat.lt_succ_self _) as
    simp only [senderList, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [hgo]
    constructor
    · rintro ⟨raws, hS, hE⟩
      exact ⟨raws, .inr hS, hE⟩
    · rintro ⟨raws, hS, hE⟩
      rcases hS with ⟨hnil, _⟩ | hS
      · cases hnil
      · exact ⟨raws, hS, hE⟩

/-! ## Elements that stand for themselves -/

/-- An element language as a relation: the value of an element is its octets. -/
def Self (p : Lang) : Bytes → Bytes → Prop := fun r a => p r ∧ a = r

theorem each2_self_eq {p : Lang} {raws es : List Bytes} (h : Each2 (Self p) raws es) :
    raws = es := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [hr.2, ih]

theorem each2_self_of_all {p : Lang} : ∀ es : List Bytes, (∀ e ∈ es, p e) → Each2 (Self p) es es
  | [], _ => .nil
  | e :: es, h =>
    .cons ⟨h e (List.mem_cons_self ..), rfl⟩
      (each2_self_of_all es (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem recipientTail_mono {p q : Lang} (hpq : ∀ r, p r → q r) {s : Bytes} {es : List Bytes}
    (h : RecipientListTail p s es) : RecipientListTail q s es ∧ ∀ e ∈ es, p e := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons w1 w2 x rest e es hw1 hw2 hopt _ ih =>
    rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
    · exact ⟨.cons hw1 hw2 (.inl ⟨rfl, rfl⟩) ih.1, by simpa using ih.2⟩
    · refine ⟨.cons hw1 hw2 (.inr ⟨hne, hpq x hp, rfl⟩) ih.1, ?_⟩
      intro e he
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons] at he
      rcases he with rfl | he
      · exact hp
      · exact ih.2 e he

theorem recipientList_mono {p q : Lang} (hpq : ∀ r, p r → q r) {s : Bytes} {es : List Bytes}
    (h : RecipientList p s es) : RecipientList q s es ∧ ∀ e ∈ es, p e := by
  obtain ⟨x, rest, eo, es', rfl, hopt, hT, rfl⟩ := h
  obtain ⟨hT', hall⟩ := recipientTail_mono hpq hT
  rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
  · exact ⟨⟨[], rest, none, es', rfl, .inl ⟨rfl, rfl⟩, hT', rfl⟩, by simpa using hall⟩
  · refine ⟨⟨x, rest, some x, es', rfl, .inr ⟨hne, hpq x hp, rfl⟩, hT', rfl⟩, ?_⟩
    intro e he
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact hp
    · exact hall e he

theorem senderTail_mono {p q : Lang} (hpq : ∀ r, p r → q r) {s : Bytes} {es : List Bytes}
    (h : SenderListTail p s es) : SenderListTail q s es ∧ ∀ e ∈ es, p e := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons w1 w2 x rest es hw1 hw2 hp _ ih =>
    refine ⟨.cons hw1 hw2 (hpq x hp) ih.1, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact hp
    · exact ih.2 e he

theorem senderList_mono {p q : Lang} (hpq : ∀ r, p r → q r) {s : Bytes} {es : List Bytes}
    (h : SenderList p s es) : SenderList q s es ∧ ∀ e ∈ es, p e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rest, es', rfl, hp, hT, rfl⟩
  · exact ⟨.inl ⟨rfl, rfl⟩, by simp⟩
  · obtain ⟨hT', hall⟩ := senderTail_mono hpq hT
    refine ⟨.inr ⟨x, rest, es', rfl, hpq x hp, hT', rfl⟩, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact hp
    · exact hall e he

/-- For elements that stand for themselves, the parser returns the elements. -/
theorem recipientList_self_iff {p : Lang} {scan : Bytes → Option (Bytes × Bytes)}
    (h : ElemScan (Self p) scan) (s : Bytes) (es : List Bytes) :
    recipientList scan s = some es ↔ RecipientList p s es := by
  rw [recipientList_iff h]
  constructor
  · rintro ⟨raws, hRL, hE⟩
    rw [← each2_self_eq hE]
    exact (recipientList_mono (fun r ⟨_, hp, _⟩ => hp) hRL).1
  · intro hRL
    obtain ⟨hRL', hall⟩ := recipientList_mono (q := fun r => ∃ a, Self p r a)
      (fun r hp => ⟨r, hp, rfl⟩) hRL
    exact ⟨es, hRL', each2_self_of_all es hall⟩

theorem senderList_self_iff {p : Lang} {scan : Bytes → Option (Bytes × Bytes)}
    (h : ElemScan (Self p) scan) (s : Bytes) (es : List Bytes) :
    senderList scan s = some es ↔ SenderList p s es := by
  rw [senderList_iff h]
  constructor
  · rintro ⟨raws, hSL, hE⟩
    rw [← each2_self_eq hE]
    exact (senderList_mono (fun r ⟨_, hp, _⟩ => hp) hSL).1
  · intro hSL
    obtain ⟨hSL', hall⟩ := senderList_mono (q := fun r => ∃ a, Self p r a)
      (fun r hp => ⟨r, hp, rfl⟩) hSL
    exact ⟨es, hSL', each2_self_of_all es hall⟩

/-! ## A list of tokens -/

/-- The scanner for a list of tokens: the longest run of tchar. -/
def scanTokenElem (s : Bytes) : Option (Bytes × Bytes) :=
  let t := s.takeWhile isTchar
  if t.isEmpty then none else some (t, s.dropWhile isTchar)

theorem isTchar_head : ∀ x : Byte, isTchar x = true → x ≠ bComma ∧ isWsp x = false := by decide

theorem scanTokenElem_ok : ElemScan (Self token) scanTokenElem where
  sound := by
    intro s a rest h
    unfold scanTokenElem at h
    simp only at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hne' : s.takeWhile isTchar ≠ [] := by
        intro hv
        simp [hv] at hne
      exact ⟨_, List.takeWhile_append_dropWhile.symm,
        ⟨(token_iff _).mpr ⟨hne', takeWhile_all isTchar s⟩, rfl⟩, hne'⟩
  complete := by
    rintro raw a rest ⟨ht, rfl⟩ hne hrest
    obtain ⟨_, hall⟩ := (token_iff _).mp ht
    obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar rest (sep_not_tchar hrest) a hall
    cases a with
    | nil => exact absurd rfl hne
    | cons x t =>
      simp only [List.cons_append] at h1 h2
      simp [scanTokenElem, h1, h2]
  head := by
    rintro x r a ⟨ht, _⟩
    have hall := ((token_iff _).mp ht).2
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact isTchar_head x hall.1
  nonempty := by
    rintro a ⟨ht, _⟩
    exact ((token_iff _).mp ht).1 rfl

/-! ## Checks

Each check runs a list parser on a short input, evaluated by the kernel. -/

/-- RFC 9110 5.6.1.2: a recipient accepts `foo,bar`, `foo ,bar,` and
`foo , ,bar,charlie`, and skips the empty elements. -/
example : recipientList scanTokenElem (str "foo,bar") = some [str "foo", str "bar"] := by
  decide +kernel
example : recipientList scanTokenElem (str "foo ,bar,") = some [str "foo", str "bar"] := by
  decide +kernel
example : recipientList scanTokenElem (str "foo , ,bar,charlie") =
    some [str "foo", str "bar", str "charlie"] := by decide +kernel

/-- RFC 9110 5.6.1.2: the empty value, `,` and `,   ,` hold no elements. -/
example : recipientList scanTokenElem [] = some [] := by decide +kernel
example : recipientList scanTokenElem (str ",") = some [] := by decide +kernel
example : recipientList scanTokenElem (str ",   ,") = some [] := by decide +kernel

/-- Elements are separated by a comma, and no whitespace comes before the first. -/
example : recipientList scanTokenElem (str "foo bar") = none := by decide +kernel
example : recipientList scanTokenElem (str " foo") = none := by decide +kernel

/-- RFC 9110 5.6.1.1: a sender generates no empty elements. -/
example : senderList scanTokenElem (str "foo , bar") = some [str "foo", str "bar"] := by
  decide +kernel
example : senderList scanTokenElem [] = some [] := by decide +kernel
example : senderList scanTokenElem (str "foo,,bar") = none := by decide +kernel
example : senderList scanTokenElem (str "foo,") = none := by decide +kernel

end Http1Spec.Ref
