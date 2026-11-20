import Http1Reference.Coding

/-!
# TE and qvalues (RFC 9110 10.1.4, 12.4.2)

A scanner for a qvalue, a scanner that reads one TE member (`trailers`, or a
transfer-coding with an optional weight) at the front of a list in one forward
pass, and the TE field value as a recipient reads it and as a sender generates it.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## qvalue -/

/-- The value of a decimal numeral read onto `acc`. -/
def qFold (acc : Nat) (s : Bytes) : Nat := s.foldl (fun a x => a * 10 + digitVal x) acc

theorem qFold_zeros : ∀ (n acc : Nat), qFold acc (List.replicate n bZero) = acc * 10 ^ n
  | 0, acc => by simp [qFold]
  | n + 1, acc => by
    have ih := qFold_zeros n (acc * 10 + digitVal bZero)
    have h0 : digitVal bZero = 0 := by decide
    simp only [qFold, List.replicate_succ, List.foldl_cons] at ih ⊢
    rw [ih, h0, Nat.add_zero, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]

theorem qFold_all_zero (n : Nat) : ∀ (f : Bytes) (acc : Nat), f.all (· == bZero) = true →
    qFold acc (f ++ List.replicate n bZero) = acc * 10 ^ (f.length + n)
  | [], acc, _ => by simpa using qFold_zeros n acc
  | y :: f, acc, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ih := qFold_all_zero n f (acc * 10 + digitVal y) h.2
    have h0 : digitVal bZero = 0 := by decide
    simp only [qFold, List.cons_append, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, h.1, h0, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_right_comm]

/-- Up to `k` more fraction digits of the class `ok`, read onto `acc`: the value
with the digits not written counted as zeros, and what follows the digits. -/
def scanQFrac (ok : Byte → Bool) : Nat → Nat → Bytes → Nat × Bytes
  | 0, acc, s => (acc, s)
  | k + 1, acc, [] => (acc * 10 ^ (k + 1), [])
  | k + 1, acc, x :: r =>
    if ok x then scanQFrac ok k (acc * 10 + digitVal x) r else (acc * 10 ^ (k + 1), x :: r)

theorem scanQFrac_spec (ok : Byte → Bool) : ∀ (k acc : Nat) (s : Bytes),
    ∃ f, s = f ++ (scanQFrac ok k acc s).2 ∧ f.length ≤ k ∧ f.all ok = true ∧
      (scanQFrac ok k acc s).1 = qFold acc (f ++ List.replicate (k - f.length) bZero)
  | 0, acc, s => ⟨[], rfl, Nat.le_refl 0, rfl, rfl⟩
  | k + 1, acc, [] => ⟨[], rfl, Nat.zero_le _, rfl, by simp [scanQFrac, qFold_zeros]⟩
  | k + 1, acc, x :: r => by
    rw [scanQFrac]
    split
    · rename_i hx
      obtain ⟨f, hs, hl, ha, hv⟩ := scanQFrac_spec ok k (acc * 10 + digitVal x) r
      refine ⟨x :: f, by rw [List.cons_append, ← hs], by simpa using hl, by simp [hx, ha], ?_⟩
      rw [hv]
      simp [qFold]
    · exact ⟨[], rfl, Nat.zero_le _, rfl, by simp [qFold_zeros]⟩

/-- Fraction digits followed by the end of the fraction (three digits read, or
something that is not such a digit) are read whole. -/
theorem scanQFrac_append (ok : Byte → Bool) : ∀ (k acc : Nat) (f rest : Bytes),
    f.length ≤ k → f.all ok = true → (f.length = k ∨ ∀ x r, rest = x :: r → ok x = false) →
    scanQFrac ok k acc (f ++ rest) = (qFold acc (f ++ List.replicate (k - f.length) bZero), rest)
  | 0, acc, f, rest, hl, _, _ => by
    cases f with
    | nil => simp [scanQFrac, qFold]
    | cons _ _ => simp at hl
  | k + 1, acc, [], rest, _, _, h => by
    cases rest with
    | nil => simp [scanQFrac, qFold_zeros]
    | cons x r =>
      have hx := h.resolve_left (by simp) x r rfl
      simp [scanQFrac, hx, qFold_zeros]
  | k + 1, acc, y :: f, rest, hl, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
    have h' : f.length = k ∨ ∀ x r, rest = x :: r → ok x = false := by
      rcases h with h | h
      · exact .inl (by simpa using h)
      · exact .inr h
    have ih := scanQFrac_append ok k (acc * 10 + digitVal y) f rest hl ha.2 h'
    simp only [List.cons_append, scanQFrac, ha.1, ite_true, ih]
    simp [qFold]

/-- qvalue at the front, one pass: its value in thousandths and what follows it.
The first digit is "0" or "1"; after "0." come up to three digits, after "1." up
to three "0" (RFC 9110 12.4.2). -/
def scanQValue : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: r =>
    if x == bZero || x == chr '1' then
      match r with
      | [] => some (digitVal x * 1000, [])
      | d :: f =>
        if d == bDot then
          some (scanQFrac (if x == bZero then isDigit else (· == bZero)) 3 (digitVal x) f)
        else some (digitVal x * 1000, r)
    else none

theorem scanQValue_bare (x : Byte) (hx : (x == bZero || x == chr '1') = true) :
    scanQValue [x] = some (digitVal x * 1000, []) := by
  rw [scanQValue.eq_def]
  simp [hx]

theorem scanQValue_other (x d : Byte) (r : Bytes) (hx : (x == bZero || x == chr '1') = true)
    (hd : (d == bDot) = false) : scanQValue (x :: d :: r) = some (digitVal x * 1000, d :: r) := by
  rw [scanQValue.eq_def]
  simp [hx, hd]

theorem scanQValue_dot (x : Byte) (f : Bytes) (hx : (x == bZero || x == chr '1') = true) :
    scanQValue (x :: bDot :: f) =
      some (scanQFrac (if x == bZero then isDigit else (· == bZero)) 3 (digitVal x) f) := by
  rw [scanQValue.eq_def]
  simp [hx]

theorem first_digit {x : Byte} (hx : (x == bZero || x == chr '1') = true) :
    x = chr '0' ∨ x = chr '1' := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  exact hx

/-- "0" or "1" alone is a qvalue. -/
theorem qvalue_bare {x : Byte} (hx : (x == bZero || x == chr '1') = true) :
    QValue [x] (digitVal x * 1000) := by
  rcases first_digit hx with rfl | rfl
  · exact .inl ⟨[], .inl ⟨rfl, rfl⟩, Nat.zero_le _, rfl, by decide⟩
  · exact .inr ⟨[], .inl ⟨rfl, rfl⟩, Nat.zero_le _, rfl, by decide⟩

/-- "0." or "1." and the fraction digits the scanner accepts after it are a
qvalue, with the value the scanner computes. -/
theorem qvalue_frac {x : Byte} (hx : (x == bZero || x == chr '1') = true) (f : Bytes)
    (hl : f.length ≤ 3) (ha : f.all (if x == bZero then isDigit else (· == bZero)) = true) :
    QValue (x :: bDot :: f) (qFold (digitVal x) (f ++ List.replicate (3 - f.length) bZero)) := by
  rcases first_digit hx with rfl | rfl
  · exact .inl ⟨f, .inr rfl, hl, ha, rfl⟩
  · have ha' : f.all (· == bZero) = true := ha
    refine .inr ⟨f, .inr rfl, hl, ha', ?_⟩
    rw [qFold_all_zero _ f _ ha', show f.length + (3 - f.length) = 3 by omega]
    decide

theorem scanQValue_sound (s : Bytes) (q : Nat) (rest : Bytes)
    (h : scanQValue s = some (q, rest)) : ∃ qs, s = qs ++ rest ∧ QValue qs q := by
  rw [scanQValue.eq_def] at h
  split at h
  · cases h
  · rename_i x r
    split at h
    · rename_i hx
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[x], rfl, qvalue_bare hx⟩
      · rename_i d f
        split at h
        · rename_i hd
          have hd' : d = bDot := by simpa using hd
          subst hd'
          simp only [Option.some.injEq] at h
          obtain ⟨fr, hs, hl, ha, hv⟩ :=
            scanQFrac_spec (if x == bZero then isDigit else (· == bZero)) 3 (digitVal x) f
          rw [h] at hs hv
          simp only at hs hv
          refine ⟨x :: bDot :: fr, by rw [hs]; rfl, ?_⟩
          rw [hv]
          exact qvalue_frac hx fr hl ha
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[x], rfl, qvalue_bare hx⟩
    · cases h

theorem not_digit_not_zero : ∀ x : Byte, isDigit x = false → (x == bZero) = false := by decide

/-- A qvalue followed by something that does not start with a digit or "." is
read whole. -/
theorem scanQValue_append (qs : Bytes) (q : Nat) (rest : Bytes) (hQ : QValue qs q)
    (hr : ∀ x r, rest = x :: r → isDigit x = false ∧ x ≠ bDot) :
    scanQValue (qs ++ rest) = some (q, rest) := by
  have h0 : (chr '0' == bZero || chr '0' == chr '1') = true := by decide
  have h1 : (chr '1' == bZero || chr '1' == chr '1') = true := by decide
  have hbare : ∀ x : Byte, (x == bZero || x == chr '1') = true →
      scanQValue ([x] ++ rest) = some (digitVal x * 1000, rest) := by
    intro x hx
    cases rest with
    | nil => exact scanQValue_bare x hx
    | cons d r =>
      refine scanQValue_other x d r hx ?_
      simpa using (hr d r rfl).2
  rcases hQ with ⟨f, hs, hl, ha, rfl⟩ | ⟨f, hs, hl, ha, rfl⟩
  · rcases hs with ⟨rfl, rfl⟩ | rfl
    · rw [hbare _ h0]
      rfl
    · have hf := scanQFrac_append isDigit 3 (digitVal (chr '0')) f rest hl ha
        (.inr (fun x r h => (hr x r h).1))
      rw [show [chr '0', bDot] ++ f ++ rest = chr '0' :: bDot :: (f ++ rest) by simp,
        scanQValue_dot _ _ h0]
      exact congrArg some hf
  · rcases hs with ⟨rfl, rfl⟩ | rfl
    · rw [hbare _ h1]
      rfl
    · have hf := scanQFrac_append (· == bZero) 3 (digitVal (chr '1')) f rest hl ha
        (.inr (fun x r h => not_digit_not_zero x (hr x r h).1))
      rw [show [chr '1', bDot] ++ f ++ rest = chr '1' :: bDot :: (f ++ rest) by simp,
        scanQValue_dot _ _ h1]
      refine (congrArg some hf).trans ?_
      rw [qFold_all_zero _ f _ ha, show f.length + (3 - f.length) = 3 by omega]
      rfl

/-- qvalue in thousandths (RFC 9110 12.4.2). -/
def parseQValue (s : Bytes) : Option Nat :=
  match scanQValue s with
  | some (q, []) => some q
  | _ => none

theorem parseQValue_iff (s : Bytes) (q : Nat) : parseQValue s = some q ↔ QValue s q := by
  constructor
  · intro h
    unfold parseQValue at h
    split at h
    · rename_i q' hq
      cases h
      obtain ⟨qs, hs, hQ⟩ := scanQValue_sound s q [] hq
      rw [List.append_nil] at hs
      exact hs ▸ hQ
    · cases h
  · intro h
    have hq := scanQValue_append s q [] h (fun x r hr => by cases hr)
    rw [List.append_nil] at hq
    simp [parseQValue, hq]

/-! ## The weight -/

/-- After the name "q" of a weight: `"=" qvalue`, with no BWS (RFC 9110 12.4.2). -/
def scanWeight : Bytes → Option (Nat × Bytes)
  | [] => none
  | e :: b => if e == bEq then scanQValue b else none

theorem scanWeight_sound (after : Bytes) (q : Nat) (rest : Bytes)
    (h : scanWeight after = some (q, rest)) :
    ∃ qs, after = bEq :: (qs ++ rest) ∧ QValue qs q := by
  cases after with
  | nil => simp [scanWeight] at h
  | cons e b =>
    rw [scanWeight] at h
    split at h
    · rename_i he
      have he' : e = bEq := by simpa using he
      obtain ⟨qs, hs, hQ⟩ := scanQValue_sound b q rest h
      exact ⟨qs, by rw [he', hs], hQ⟩
    · cases h

/-! ## Case-insensitive names -/

theorem isTchar_lowerByte : ∀ x : Byte, isTchar (lowerByte x) = isTchar x := by decide

/-- Octets that are "trailers" in some case are a token. -/
theorem ci_trailers_token {s : Bytes} (h : ciEq s (str "trailers") = true) :
    s.all isTchar = true ∧ s ≠ [] := by
  have h' : lowerBytes s = lowerBytes (str "trailers") := eq_of_beq h
  refine ⟨?_, ?_⟩
  · have hall : (lowerBytes s).all isTchar = true := by
      rw [h']
      decide
    simp only [lowerBytes, List.all_map] at hall
    rw [← hall]
    congr 1
    funext x
    exact (isTchar_lowerByte x).symm
  · intro hs
    rw [hs] at h
    exact absurd h (by decide)

/-- Octets that go on with something that is not a tchar are not "trailers". -/
theorem not_ci_trailers (pre tail : Bytes) (hne : tail ≠ [])
    (hhead : ∀ x r, tail = x :: r → isTchar x = false) :
    ¬ ciEq (pre ++ tail) (str "trailers") = true := by
  intro h
  cases tail with
  | nil => exact hne rfl
  | cons z t =>
    have hall := (ci_trailers_token h).1
    simp only [List.all_append, List.all_cons, Bool.and_eq_true] at hall
    rw [hhead z t rfl] at hall
    exact absurd hall.2.1 (by simp)

/-- The name "q" in some case, and then "=", is "q=" in some case. -/
theorem ci_q_eq {n : Bytes} (h : ciEq n (str "q") = true) :
    ciEq (n ++ [bEq]) (str "q=") = true := by
  have h' : lowerBytes n = lowerBytes (str "q") := eq_of_beq h
  unfold ciEq lowerBytes at *
  rw [List.map_append, h']
  decide

theorem lower_eq_sign : ∀ b : Byte, lowerByte b = 0x3D → b = bEq := by decide

theorem lower_q : ∀ a : Byte, lowerByte a = 0x71 →
    ciEq [a] (str "q") = true ∧ isTchar a = true := by decide

/-- "q=" in some case is one octet that is "q" in some case, and "=". -/
theorem ci_q_eq_split {qn : Bytes} (h : ciEq qn (str "q=") = true) :
    ∃ a, qn = [a, bEq] ∧ ciEq [a] (str "q") = true ∧ isTchar a = true := by
  have h' : List.map lowerByte qn = List.map lowerByte (str "q=") := eq_of_beq h
  have e : List.map lowerByte (str "q=") = [0x71, 0x3D] := by decide
  rw [e] at h'
  cases qn with
  | nil => cases h'
  | cons a t =>
    cases t with
    | nil => simp at h'
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h'
        obtain ⟨hq, ht⟩ := lower_q a h'.1
        exact ⟨a, by rw [lower_eq_sign b h'.2], hq, ht⟩
      | cons _ _ => simp at h'

theorem sep_not_digit {rest : Bytes} (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → isDigit x = false ∧ x ≠ bDot := by
  have hw : ∀ x : Byte, isWsp x = true → isDigit x = false ∧ x ≠ bDot := by decide
  intro x r hx
  rcases sep_head h x r hx with rfl | hx'
  · decide
  · exact hw x hx'

/-- No octets are no parameters. -/
theorem transferParams_nil {B : Lang} {ps : List (Bytes × Bytes)}
    (h : TransferParams B [] ps) : ps = [] := by
  generalize hp : ([] : Bytes) = p at h
  cases h with
  | nil => rfl
  | cons _ _ _ _ => simp at hp

/-! ## TE members -/

/-- t-codings = "trailers" / ( transfer-coding [ weight ] ) at the front (RFC 9110 10.1.4).
A parameter named "q" is the weight and ends the member. A coding named
"trailers" with no parameter and no weight is the member `trailers`. -/
def scanTEMember (bws : Bool) (s : Bytes) : Option (TEMember × Bytes) :=
  let t := scanToken s
  if t.1.isEmpty then none
  else
    match scanParams bws true (t.2.length + 1) t.2 with
    | none => none
    | some (ps, .rest rest) =>
      if ps.isEmpty && ciEq t.1 (str "trailers") then some (.trailers, rest)
      else some (.coding ⟨t.1, ps⟩ none, rest)
    | some (ps, .weight after) =>
      (scanWeight after).map (fun p => (.coding ⟨t.1, ps⟩ (some p.1), p.2))

theorem scanTEMember_ok (bws : Bool) :
    ElemScan (TEMemberParseB (bwsLang bws)) (scanTEMember bws) where
  sound := by
    intro s m rest h
    unfold scanTEMember at h
    obtain ⟨hts, htall, _⟩ := scanToken_spec s
    generalize scanToken s = t at h hts htall
    obtain ⟨n, after⟩ := t
    simp only at h hts htall
    split at h
    · cases h
    · rename_i hne
      have hne' : n ≠ [] := fun hv => by simp [hv] at hne
      have hn : token n := (token_iff n).mpr ⟨hne', htall⟩
      have hnonempty : ∀ t : Bytes, n ++ t ≠ [] :=
        fun t hv => hne' (List.append_eq_nil_iff.mp hv).1
      split at h
      · cases h
      · rename_i ps rest' hsp
        obtain ⟨hnoq, hrest, _⟩ := scanParams_sound bws true _ _ _ _ hsp
        obtain ⟨praw, hr, hP⟩ := hrest _ rfl
        have hnoq' : ∀ p ∈ ps, ciEq p.1 (str "q") = false := by simpa using hnoq
        split at h
        · rename_i htr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, List.isEmpty_iff] at htr
          obtain ⟨rfl, hci⟩ := htr
          cases hP
          exact ⟨n, by rw [hts, hr]; simp, .inl ⟨hci, rfl⟩, hne'⟩
        · rename_i htr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨n ++ praw, by rw [hts, hr]; simp, .inr ⟨?_, n ++ praw, [], ⟨n, ps⟩, none,
            by simp, ⟨praw, rfl, hn, hP⟩, hnoq', .inl ⟨rfl, rfl⟩, rfl⟩, hnonempty _⟩
          intro hci
          by_cases hpraw : praw = []
          · subst hpraw
            have hps := transferParams_nil hP
            subst hps
            rw [List.append_nil] at hci
            have hci' : ciEq n (str "trailers") = true := hci
            exact htr (by simp [hci'])
          · exact not_ci_trailers n praw hpraw
              (by simpa using transferParams_head hP [] (fun _ _ h => by cases h)) hci
      · rename_i ps after' hsp
        obtain ⟨hnoq, _, hweight⟩ := scanParams_sound bws true _ _ _ _ hsp
        obtain ⟨_, praw, w1, w2, qn, hr, hP, hw1, hw2, _, hq⟩ := hweight _ rfl
        have hnoq' : ∀ p ∈ ps, ciEq p.1 (str "q") = false := by simpa using hnoq
        cases hw : scanWeight after' with
        | none => simp [hw] at h
        | some p =>
          obtain ⟨qv, rest1⟩ := p
          simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨qs, hafter, hQ⟩ := scanWeight_sound after' qv rest1 hw
          refine ⟨n ++ praw ++ (w1 ++ [bSemi] ++ w2 ++ (qn ++ [bEq]) ++ qs),
            by rw [hts, hr, hafter]; simp, .inr ⟨?_, n ++ praw,
              w1 ++ [bSemi] ++ w2 ++ (qn ++ [bEq]) ++ qs, ⟨n, ps⟩, some qv, rfl,
              ⟨praw, rfl, hn, hP⟩, hnoq',
              .inr ⟨qv, ⟨w1, w2, qn ++ [bEq], qs, rfl, hw1, hw2, ci_q_eq hq, hQ⟩, rfl⟩, rfl⟩, ?_⟩
          · have htl : ∀ x r, w1 ++ bSemi :: (w2 ++ (qn ++ [bEq]) ++ qs) = x :: r →
                isTchar x = false := ows_sep_head w1 bSemi _ hw1 (by decide)
            have hne2 : praw ++ (w1 ++ bSemi :: (w2 ++ (qn ++ [bEq]) ++ qs)) ≠ [] := by simp
            have hnot := not_ci_trailers n _ hne2 (transferParams_head hP _ htl)
            rw [show n ++ praw ++ (w1 ++ [bSemi] ++ w2 ++ (qn ++ [bEq]) ++ qs) =
              n ++ (praw ++ (w1 ++ bSemi :: (w2 ++ (qn ++ [bEq]) ++ qs))) by simp]
            exact hnot
          · rw [List.append_assoc]
            exact hnonempty _
  complete := by
    rintro raw m rest hR _ hrest
    have htail := sep_not_tchar hrest
    have hstop := fun fuel => scanParams_stop bws true fuel rest (sep_not_semi hrest)
    rcases hR with ⟨hci, rfl⟩ | ⟨hnci, c, w, tc, q, rfl, ⟨praw, rfl, hn, hP⟩, hnoq, hw, rfl⟩
    · obtain ⟨hall, hne⟩ := ci_trailers_token hci
      have ht : scanToken (raw ++ rest) = (raw, rest) := scanToken_append raw rest hall htail
      have hsp : scanParams bws true (rest.length + 1) rest = some ([], .rest rest) := hstop _
      have hne' : raw.isEmpty = false := by
        cases raw with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      have hci' : ciEq raw (str "trailers") = true := hci
      simp only [scanTEMember, ht, hne', hsp, hci', List.isEmpty_nil, Bool.and_self, ite_true,
        Bool.false_eq_true, ite_false]
    · have hnoq' : ∀ p ∈ tc.params, (true && ciEq p.1 (str "q")) = false := by simpa using hnoq
      obtain ⟨hne, hall⟩ := (token_iff _).mp hn
      have hne' : tc.name.isEmpty = false := by
        cases hname : tc.name with
        | nil => exact absurd hname hne
        | cons _ _ => rfl
      rcases hw with ⟨rfl, rfl⟩ | ⟨qv, ⟨w1, w2, qn, qs, rfl, hw1, hw2, hqn, hQ⟩, rfl⟩
      · have ht : scanToken (tc.name ++ (praw ++ rest)) = (tc.name, praw ++ rest) :=
          scanToken_append _ _ hall (transferParams_head hP rest htail)
        have hsp := scanParams_complete bws true hP hnoq' rest htail (.rest rest) hstop
        have htr : (tc.params.isEmpty && ciEq tc.name (str "trailers")) = false := by
          cases hb : (tc.params.isEmpty && ciEq tc.name (str "trailers")) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
            rw [hb.1] at hP
            cases hP
            have hci : litCI (str "trailers") (tc.name ++ [] ++ []) := by
              rw [List.append_nil, List.append_nil]
              exact hb.2
            exact absurd hci hnci
        simp only [scanTEMember, List.append_nil, List.append_assoc, ht, hne', hsp, htr,
          Bool.false_eq_true, ite_false]
      · obtain ⟨a, rfl, hqa, hta⟩ := ci_q_eq_split hqn
        obtain ⟨tail, htaildef⟩ : ∃ tail, tail = w1 ++ [bSemi] ++ w2 ++ [a] ++ (bEq :: (qs ++ rest)) :=
          ⟨_, rfl⟩
        have htl : ∀ x r, tail = x :: r → isTchar x = false := by
          intro x r h
          rw [htaildef, show w1 ++ [bSemi] ++ w2 ++ [a] ++ (bEq :: (qs ++ rest)) =
            w1 ++ bSemi :: (w2 ++ [a] ++ (bEq :: (qs ++ rest))) by simp] at h
          exact ows_sep_head w1 bSemi _ hw1 (by decide) x r h
        have ht : scanToken (tc.name ++ (praw ++ tail)) = (tc.name, praw ++ tail) :=
          scanToken_append _ _ hall (transferParams_head hP tail htl)
        have hta' : token [a] := (token_iff _).mpr ⟨by simp, by simp [hta]⟩
        have hstopw : ∀ fuel, scanParams bws true (fuel + 1) tail =
            some ([], .weight (bEq :: (qs ++ rest))) := by
          intro fuel
          rw [htaildef]
          refine scanParams_weight bws fuel w1 w2 [a] _ hw1 hw2 hta' ?_ hqa
          intro x r h
          cases h
          decide
        have hsp := scanParams_complete bws true hP hnoq' tail htl _ hstopw
        have hqv : scanQValue (qs ++ rest) = some (qv, rest) :=
          scanQValue_append qs qv rest hQ (sep_not_digit hrest)
        have heq : tc.name ++ praw ++ (w1 ++ [bSemi] ++ w2 ++ [a, bEq] ++ qs) ++ rest =
            tc.name ++ (praw ++ tail) := by
          rw [htaildef]
          simp
        rw [heq]
        simp only [scanTEMember, ht, hne', hsp, scanWeight, beq_self_eq_true, ite_true, hqv,
          Option.map_some, Bool.false_eq_true, ite_false]
  head := by
    rintro x r m (⟨hci, _⟩ | ⟨_, c, w, tc, q, hs, ⟨praw, rfl, hn, _⟩, _⟩)
    · have hall := (ci_trailers_token hci).1
      simp only [List.all_cons, Bool.and_eq_true] at hall
      exact isTchar_head x hall.1
    · exact isTchar_head x
        (token_append_head tc.name (praw ++ w) hn x r (by rw [hs, List.append_assoc]))
  nonempty := by
    rintro m (⟨hci, _⟩ | ⟨_, c, w, tc, q, hs, ⟨praw, rfl, hn, _⟩, _⟩)
    · have hci' : ciEq [] (str "trailers") = true := hci
      exact absurd hci' (by decide)
    · have h1 := (List.append_eq_nil_iff.mp hs.symm).1
      exact ((token_iff _).mp hn).1 (List.append_eq_nil_iff.mp h1).1

/-! ## TE -/

/-- TE as a recipient reads the combined field value. -/
def parseTE (v : Bytes) : Option (List TEMember) := recipientList (scanTEMember true) v

theorem parseTE_iff (v : Bytes) (ms : List TEMember) : parseTE v = some ms ↔ TEValue v ms :=
  recipientList_iff (scanTEMember_ok true) v ms

/-- TE as a sender generates it. -/
def parseSenderTE (v : Bytes) : Option (List TEMember) := senderList (scanTEMember false) v

theorem parseSenderTE_iff (v : Bytes) :
    (parseSenderTE v).isSome = true ↔
      ∃ raws ms, SenderList (fun r => ∃ m, TEMemberParseB (lit []) r m) v raws ∧
        Each2 (TEMemberParseB (lit [])) raws ms := by
  constructor
  · intro h
    cases hp : parseSenderTE v with
    | none => simp [hp] at h
    | some ms =>
      obtain ⟨raws, h1, h2⟩ := (senderList_iff (scanTEMember_ok false) v ms).mp hp
      exact ⟨raws, ms, h1, h2⟩
  · rintro ⟨raws, ms, h1, h2⟩
    have hp : parseSenderTE v = some ms :=
      (senderList_iff (scanTEMember_ok false) v ms).mpr ⟨raws, h1, h2⟩
    rw [hp]
    rfl

/-! ## Checks

Each check runs the parser on a short input. `decide +kernel` has the kernel
evaluate it, as in `Coding.lean`. -/

/-- RFC 9110 10.1.4: `TE: deflate`. -/
example : parseTE (str "deflate") = some [.coding ⟨str "deflate", []⟩ none] := by decide +kernel

/-- RFC 9110 10.1.4: `TE:`, the empty field value. -/
example : parseTE [] = some [] := by decide +kernel

/-- RFC 9110 10.1.4: `TE: trailers, deflate;q=0.5`. -/
example : parseTE (str "trailers, deflate;q=0.5") =
    some [.trailers, .coding ⟨str "deflate", []⟩ (some 500)] := by decide +kernel

/-- The sender form of the same value. -/
example : parseSenderTE (str "trailers, deflate;q=0.5") =
    some [.trailers, .coding ⟨str "deflate", []⟩ (some 500)] := by decide +kernel

/-- A coding with a weight: `deflate;q=0.5`. -/
example : parseTE (str "deflate;q=0.5") = some [.coding ⟨str "deflate", []⟩ (some 500)] := by
  decide +kernel

/-- The weight ends the member; the whitespace before the comma is not part of it. -/
example : scanTEMember true (str "gzip;q=0.5 , x") =
    some (.coding ⟨str "gzip", []⟩ (some 500), str " , x") := by decide +kernel

/-- "trailers" is case-insensitive, and alone it is the member `trailers`. -/
example : scanTEMember true (str "Trailers") = some (.trailers, []) := by decide +kernel

/-- With a weight, "trailers" is a coding name. -/
example : parseTE (str "trailers;q=0.5") = some [.coding ⟨str "trailers", []⟩ (some 500)] := by
  decide +kernel

/-- Parameters before the weight, and "Q=" in upper case. -/
example : parseTE (str "x;a=b ; Q=1") =
    some [.coding ⟨str "x", [(str "a", str "b")]⟩ (some 1000)] := by decide +kernel

/-- A quoted parameter value with a quoted-pair: the value is unquoted. -/
example : parseTE (str "x;a=\"b\\\"c\"") =
    some [.coding ⟨str "x", [(str "a", str "b\"c")]⟩ none] := by decide +kernel

/-- A recipient skips empty list elements (RFC 9110 5.6.1.2). -/
example : parseTE (str "trailers,, gzip ,") =
    some [.trailers, .coding ⟨str "gzip", []⟩ none] := by decide +kernel

/-- A recipient accepts BWS around the "=" of a parameter (RFC 9110 5.6.3). -/
example : parseTE (str "x;a = b") = some [.coding ⟨str "x", [(str "a", str "b")]⟩ none] := by
  decide +kernel

/-- A sender generates no BWS (RFC 9110 5.6.3). -/
example : parseSenderTE (str "x;a = b") = none := by decide +kernel

/-- The weight has no BWS: a "q" parameter with BWS is neither a weight nor a parameter. -/
example : parseTE (str "gzip;q =1") = none := by decide +kernel

/-- Nothing follows the weight in a member. -/
example : parseTE (str "gzip;q=0.5;a=b") = none := by decide +kernel

/-- Whitespace before the first element is not part of the list syntax. -/
example : parseTE (str " gzip") = none := by decide +kernel

/-- An unclosed quoted-string. -/
example : parseTE (str "x;a=\"b") = none := by decide +kernel

/-- qvalue: at most three digits after the point, and "1" only with zeros. -/
example : parseQValue (str "0.5") = some 500 := by decide +kernel
example : parseQValue (str "0.123") = some 123 := by decide +kernel
example : parseQValue (str "0") = some 0 := by decide +kernel
example : parseQValue (str "1") = some 1000 := by decide +kernel
example : parseQValue (str "1.000") = some 1000 := by decide +kernel
example : parseQValue (str "0.") = some 0 := by decide +kernel
example : parseQValue (str "1.001") = none := by decide +kernel
example : parseQValue (str "0.1234") = none := by decide +kernel
example : parseQValue (str ".5") = none := by decide +kernel
example : parseTE (str "gzip;q=1.001") = none := by decide +kernel

end Http1Spec.Ref
