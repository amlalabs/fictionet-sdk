import Http1Reference.Lang

/-!
# Tokens and quoted strings (RFC 9110 5.6.2, 5.6.4)

Scanners that read one token or one quoted-string at the front of a list, each
in one forward pass, with the theorem tying it to the spec's relation.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## The longest run of a class at the front of a list -/

theorem takeWhile_all {α : Type} (p : α → Bool) : ∀ l : List α, (l.takeWhile p).all p = true
  | [] => rfl
  | x :: l => by cases h : p x <;> simp [h, takeWhile_all p l]

/-- What `dropWhile` leaves does not start with an octet of the class. -/
theorem dropWhile_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α) (r : List α), l.dropWhile p = x :: r → p x = false
  | [], _, _, h => by simp at h
  | y :: l, x, r, h => by
    cases hy : p y
    · simp only [List.dropWhile_cons, hy, Bool.false_eq_true, ite_false, List.cons.injEq] at h
      rw [← h.1]
      exact hy
    · simp only [List.dropWhile_cons, hy, ite_true] at h
      exact dropWhile_head p l x r h

/-- A run of the class, followed by something that does not start with the class,
is read whole. -/
theorem takeWhile_dropWhile_append {α : Type} (p : α → Bool) (b : List α)
    (hb : ∀ x r, b = x :: r → p x = false) :
    ∀ a : List α, a.all p = true → (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b
  | [], _ => by
    cases b with
    | nil => simp
    | cons x r => simp [hb x r rfl]
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := takeWhile_dropWhile_append p b hb a h.2
    simp [h.1, ih1, ih2]

/-- Dropping the class at the front goes through a leading run of the class. -/
theorem dropWhile_append_all {α : Type} (p : α → Bool) (b : List α) :
    ∀ a : List α, a.all p = true → (a ++ b).dropWhile p = b.dropWhile p
  | [], _ => rfl
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, dropWhile_append_all p b a h.2]

theorem dropWhile_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  simp only [List.length_append] at h
  omega

/-- Nothing of the class at the front: `dropWhile` changes nothing. -/
theorem dropWhile_of_head {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x r, l = x :: r → p x = false) : l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons x r => simp [h x r rfl]

/-! ## Octet classes -/

theorem token_iff (s : Bytes) : token s ↔ s ≠ [] ∧ s.all isTchar = true := by
  rw [← tokenB_iff]
  cases s <;> simp [tokenB]

theorem ows_iff (s : Bytes) : OWS s ↔ s.all isWsp = true := (owsB_iff s).symm

theorem isTchar_ne_dquote : ∀ x : Byte, isTchar x = true → (x == bDQUOTE) = false := by decide

theorem isWsp_not_tchar : ∀ x : Byte, isWsp x = true → isTchar x = false := by decide

theorem isQdtext_plain :
    ∀ x : Byte, isQdtext x = true → (x == bDQUOTE) = false ∧ (x == bBackslash) = false := by
  decide

/-! ## Tokens -/

/-- The longest run of tchar at the front, and what follows it. -/
def scanToken (s : Bytes) : Bytes × Bytes := (s.takeWhile isTchar, s.dropWhile isTchar)

/-- A run of tchar followed by something that does not start with a tchar is the
run the scanner returns. -/
theorem scanToken_append (t rest : Bytes) (ht : t.all isTchar = true)
    (hr : ∀ x r, rest = x :: r → isTchar x = false) : scanToken (t ++ rest) = (t, rest) := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar rest hr t ht
  simp [scanToken, h1, h2]

/-- What the scanner returns: the input split in two, a run of tchar, and a rest
that does not start with a tchar. -/
theorem scanToken_spec (s : Bytes) :
    s = (scanToken s).1 ++ (scanToken s).2 ∧ (scanToken s).1.all isTchar = true ∧
      ∀ x r, (scanToken s).2 = x :: r → isTchar x = false :=
  ⟨List.takeWhile_append_dropWhile.symm, takeWhile_all isTchar s, dropWhile_head isTchar s⟩

/-! ## Quoted strings -/

/-- The inside of a quoted-string, read after its opening DQUOTE: the value (each
quoted-pair replaced by its second octet, RFC 9110 5.6.4) and what follows the
closing DQUOTE. `none` when the string is not closed or holds an octet that is
neither qdtext nor a quoted-pair. -/
def scanQuoted : Bytes → Option (Bytes × Bytes)
  | [] => none
  | x :: r =>
    if x == bDQUOTE then some ([], r)
    else if x == bBackslash then
      match r with
      | [] => none
      | y :: r' =>
        if isQuotedPairChar y then (scanQuoted r').map (fun p => (y :: p.1, p.2)) else none
    else if isQdtext x then (scanQuoted r).map (fun p => (x :: p.1, p.2))
    else none

theorem scanQuoted_sound : ∀ (s v rest : Bytes), scanQuoted s = some (v, rest) →
    ∃ body, s = body ++ bDQUOTE :: rest ∧ QuotedBody body v
  | [], _, _, h => by simp [scanQuoted] at h
  | [x], v, rest, h => by
    rw [scanQuoted] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simpa using hx, .nil⟩
    · split at h
      · simp at h
      · split at h
        · simp [scanQuoted] at h
        · simp at h
  | x :: y :: r, v, rest, h => by
    rw [scanQuoted] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simpa using hx, .nil⟩
    · split at h
      · rename_i hx
        split at h
        · rename_i hy
          cases hq : scanQuoted r with
          | none => simp [hq] at h
          | some p =>
            obtain ⟨v', rest'⟩ := p
            simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨body, rfl, hb⟩ := scanQuoted_sound r v' rest' hq
            exact ⟨bBackslash :: y :: body, by simpa using hx, .pair hy hb⟩
        · simp at h
      · split at h
        · rename_i hx
          cases hq : scanQuoted (y :: r) with
          | none => simp [hq] at h
          | some p =>
            obtain ⟨v', rest'⟩ := p
            simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨body, hs, hb⟩ := scanQuoted_sound (y :: r) v' rest' hq
            exact ⟨x :: body, by rw [hs]; rfl, .qdtext hx hb⟩
        · simp at h

theorem scanQuoted_complete (body v rest : Bytes) (h : QuotedBody body v) :
    scanQuoted (body ++ bDQUOTE :: rest) = some (v, rest) := by
  induction h with
  | nil => rw [scanQuoted.eq_def]; simp
  | @qdtext x r v hx _ ih =>
    obtain ⟨h1, h2⟩ := isQdtext_plain x hx
    rw [List.cons_append, scanQuoted.eq_def]; simp [h1, h2, hx, ih]
  | @pair x r v hx _ ih =>
    have h1 : (bBackslash == bDQUOTE) = false := by decide
    rw [List.cons_append, List.cons_append, scanQuoted.eq_def]; simp [h1, hx, ih]

theorem scanQuoted_iff (s v rest : Bytes) :
    scanQuoted s = some (v, rest) ↔ ∃ body, s = body ++ bDQUOTE :: rest ∧ QuotedBody body v :=
  ⟨scanQuoted_sound s v rest, fun ⟨body, hs, hb⟩ => hs ▸ scanQuoted_complete body v rest hb⟩

/-- A whole quoted-string and its value. -/
def parseQuoted : Bytes → Option Bytes
  | x :: r =>
    if x == bDQUOTE then
      match scanQuoted r with
      | some (v, []) => some v
      | _ => none
    else none
  | [] => none

theorem parseQuoted_iff (raw v : Bytes) : parseQuoted raw = some v ↔ QuotedString raw v := by
  constructor
  · intro h
    cases raw with
    | nil => simp [parseQuoted] at h
    | cons x r =>
      rw [parseQuoted] at h
      split at h
      · rename_i hx
        split at h
        · rename_i v' hq
          cases h
          obtain ⟨body, rfl, hb⟩ := scanQuoted_sound r v [] hq
          exact ⟨body, by simpa using hx, hb⟩
        · cases h
      · cases h
  · rintro ⟨body, rfl, hb⟩
    simp [parseQuoted, scanQuoted_complete body v [] hb]

/-- `token / quoted-string` at the front: its value and what follows it. A token
is read to its longest extent. -/
def scanTokenOrQuoted : Bytes → Option (Bytes × Bytes)
  | [] => none
  | x :: r =>
    if x == bDQUOTE then scanQuoted r
    else
      let t := scanToken (x :: r)
      if t.1.isEmpty then none else some t

/-- The scanner returns `(v, rest)` exactly when the input is `raw ++ rest` for a
`token / quoted-string` `raw` with value `v`, and a token `raw` is not followed
by another tchar (so `raw` is the whole token). -/
theorem scanTokenOrQuoted_iff (s v rest : Bytes) :
    scanTokenOrQuoted s = some (v, rest) ↔
      ∃ raw, s = raw ++ rest ∧ TokenOrQuoted raw v ∧
        (token raw → ∀ x r, rest = x :: r → isTchar x = false) := by
  constructor
  · intro h
    cases s with
    | nil => simp [scanTokenOrQuoted] at h
    | cons x r =>
      rw [scanTokenOrQuoted] at h
      split at h
      · rename_i hx
        obtain ⟨body, rfl, hb⟩ := scanQuoted_sound r v rest h
        have hx' : x = bDQUOTE := by simpa using hx
        subst hx'
        refine ⟨[bDQUOTE] ++ body ++ [bDQUOTE], by simp, .inr ⟨body, rfl, hb⟩, ?_⟩
        intro ht
        have := ((token_iff _).mp ht).2
        simp [show isTchar bDQUOTE = false by decide] at this
      · simp only at h
        split at h
        · cases h
        · rename_i hne
          simp only [Option.some.injEq] at h
          obtain ⟨hs, hall, hhead⟩ := scanToken_spec (x :: r)
          rw [h] at hs hall hhead hne
          refine ⟨v, hs, .inl ⟨(token_iff v).mpr ⟨?_, hall⟩, rfl⟩, fun _ => hhead⟩
          intro hv
          simp [hv] at hne
  · rintro ⟨raw, rfl, hT, hn⟩
    rcases hT with ⟨ht, rfl⟩ | ⟨body, rfl, hb⟩
    · obtain ⟨hne, hall⟩ := (token_iff _).mp ht
      cases v with
      | nil => exact absurd rfl hne
      | cons x t =>
        have hx : isTchar x = true := by
          simp only [List.all_cons, Bool.and_eq_true] at hall
          exact hall.1
        have hs := scanToken_append (x :: t) rest hall (hn ht)
        simp only [List.cons_append] at hs
        simp [scanTokenOrQuoted, isTchar_ne_dquote x hx, hs]
    · simp [scanTokenOrQuoted, scanQuoted_complete body v rest hb]

/-- A whole `token / quoted-string` and its value. -/
def parseTokenOrQuoted (raw : Bytes) : Option Bytes :=
  match scanTokenOrQuoted raw with
  | some (v, []) => some v
  | _ => none

theorem parseTokenOrQuoted_iff (raw v : Bytes) :
    parseTokenOrQuoted raw = some v ↔ TokenOrQuoted raw v := by
  constructor
  · intro h
    unfold parseTokenOrQuoted at h
    split at h
    · rename_i v' hq
      cases h
      obtain ⟨raw', hs, hT, _⟩ := (scanTokenOrQuoted_iff raw v []).mp hq
      rw [List.append_nil] at hs
      exact hs ▸ hT
    · cases h
  · intro h
    have hq := (scanTokenOrQuoted_iff raw v []).mpr
      ⟨raw, by simp, h, fun _ x r hr => by cases hr⟩
    simp [parseTokenOrQuoted, hq]

/-! ## Checks

Each check runs a scanner on a short input, evaluated by the kernel. -/

/-- A token ends at the first octet that is not a tchar. -/
example : scanToken (str "gzip, x") = (str "gzip", str ", x") := by decide +kernel

/-- A quoted-pair stands for its second octet (RFC 9110 5.6.4). -/
example : scanQuoted (str "a\\\"b\" x") = some (str "a\"b", str " x") := by decide +kernel

example : parseQuoted (str "\"a b\"") = some (str "a b") := by decide +kernel

/-- An unclosed quoted-string, and one that ends inside a quoted-pair. -/
example : parseQuoted (str "\"a") = none := by decide +kernel
example : parseQuoted (str "\"a\\") = none := by decide +kernel

/-- A quoted-string ends at its closing DQUOTE; a token at its last tchar. -/
example : scanTokenOrQuoted (str "\"a\"b") = some (str "a", str "b") := by decide +kernel
example : scanTokenOrQuoted (str "ab=c") = some (str "ab", str "=c") := by decide +kernel
example : scanTokenOrQuoted (str "=c") = none := by decide +kernel
example : parseTokenOrQuoted (str "a b") = none := by decide +kernel

end Http1Spec.Ref
