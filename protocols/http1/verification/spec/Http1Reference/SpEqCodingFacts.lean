import Http1Reference.SpEq

/-!
# Scanners and runs of SP

How the octets with each run of SP cut to one SP (`squashGo false`) pass through
the pieces every list scanner is made of: skipping whitespace, a run of octets
that are not SP, and the recipient list parser (RFC 9110 5.6.1.2).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

namespace ClientFacts

/-! ## The squashed octets -/

theorem squashGo_false_cons (x : Byte) (r : Bytes) :
    squashGo false (x :: r) = x :: squashGo (x == bSP) r := by
  by_cases h : (x == bSP) = true <;> simp [squashGo, h]

theorem squashGo_length_le : ∀ (s : Bytes) (b : Bool), (squashGo b s).length ≤ s.length
  | [], _ => Nat.le_refl _
  | x :: r, b => by
    have h1 := squashGo_length_le r true
    have h2 := squashGo_length_le r false
    by_cases hx : (x == bSP) = true
    · cases b <;> simp only [squashGo, hx, ite_true, List.length_cons] <;> simp <;> omega
    · simp only [squashGo, hx, List.length_cons]
      simp
      omega

theorem squashGo_false_isEmpty (s : Bytes) : (squashGo false s).isEmpty = s.isEmpty := by
  cases s with
  | nil => rfl
  | cons x r => rw [squashGo_false_cons]; rfl

theorem isWsp_sp {x : Byte} (h : (x == bSP) = true) : isWsp x = true := by
  simp [isWsp, h]

/-- Skipping whitespace on the squashed octets leaves the squashed rest. -/
theorem squashGo_dropWhile_wsp : ∀ (s : Bytes) (b : Bool),
    (squashGo b s).dropWhile isWsp = squashGo false (s.dropWhile isWsp)
  | [], _ => rfl
  | x :: r, b => by
    by_cases hx : (x == bSP) = true
    · have hw := isWsp_sp hx
      cases b
      · simp only [squashGo, hx, ite_true, List.dropWhile_cons, hw]
        simp only [Bool.false_eq_true, ite_false, List.dropWhile_cons, hw, ite_true]
        exact squashGo_dropWhile_wsp r true
      · simp only [squashGo, hx, ite_true, List.dropWhile_cons, hw]
        exact squashGo_dropWhile_wsp r true
    · by_cases hw : isWsp x = true
      · simp only [squashGo, hx, List.dropWhile_cons, hw, ite_true]
        simp only [Bool.false_eq_true, ite_false, List.dropWhile_cons, hw, ite_true]
        exact squashGo_dropWhile_wsp r false
      · simp only [squashGo, hx, List.dropWhile_cons, hw]
        simp [hw, squashGo, hx]

/-- A run of octets that are not SP is the same run on the squashed octets. -/
theorem squashGo_takeWhile (p : Byte → Bool) (hp : p bSP = false) : ∀ s : Bytes,
    (squashGo false s).takeWhile p = s.takeWhile p
  | [] => rfl
  | x :: r => by
    rw [squashGo_false_cons]
    by_cases hx : p x = true
    · have hs : (x == bSP) = false := by
        cases hxs : x == bSP with
        | false => rfl
        | true => rw [eq_of_beq hxs, hp] at hx; cases hx
      simp only [List.takeWhile_cons, hx, ite_true, hs]
      rw [squashGo_takeWhile p hp r]
    · simp [hx]

/-- What follows a run of octets that are not SP, squashed, is what follows the
run on the squashed octets. -/
theorem squashGo_dropWhile (p : Byte → Bool) (hp : p bSP = false) : ∀ s : Bytes,
    (squashGo false s).dropWhile p = squashGo false (s.dropWhile p)
  | [] => rfl
  | x :: r => by
    by_cases hx : p x = true
    · have hs : (x == bSP) = false := by
        cases hxs : x == bSP with
        | false => rfl
        | true => rw [eq_of_beq hxs, hp] at hx; cases hx
      rw [squashGo_false_cons]
      simp only [List.dropWhile_cons, hx, ite_true, hs]
      exact squashGo_dropWhile p hp r
    · rw [squashGo_false_cons]
      simp only [List.dropWhile_cons, hx]
      simp [squashGo_false_cons]

theorem scanToken_squash (s : Bytes) :
    scanToken (squashGo false s) = ((scanToken s).1, squashGo false (scanToken s).2) := by
  have hp : isTchar bSP = false := by decide
  simp only [scanToken, squashGo_takeWhile isTchar hp, squashGo_dropWhile isTchar hp]

/-! ## The recipient list -/

/-- An element scanner reads the squashed octets as it reads the octets: it
fails on both or returns elements with the same `key` and squashed what it
left. -/
def ScanSq {α β : Type} (key : α → β) (scan : Bytes → Option (α × Bytes)) : Prop :=
  ∀ s, (scan (squashGo false s)).map (fun p => (key p.1, p.2)) =
    (scan s).map (fun p => (key p.1, squashGo false p.2))

theorem map_append_congr {α β : Type} (key : α → β) {e e' : List α}
    (he : e'.map key = e.map key) {o o' : Option (List α)}
    (ho : o'.map (List.map key) = o.map (List.map key)) :
    (o'.map (e' ++ ·)).map (List.map key) = (o.map (e ++ ·)).map (List.map key) := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some l' => simp at ho
  | some l => cases o' with
    | none => simp at ho
    | some l' =>
      simp only [Option.map_some, Option.some.injEq] at ho
      simp [he, ho]

/-- The recipient list parser reads the squashed octets as it reads the octets,
with any fuel that covers them. -/
theorem recipientListGo_squash {α β : Type} (key : α → β) {scan : Bytes → Option (α × Bytes)}
    (hsq : ScanSq key scan)
    (hlen : ∀ s a rest, scan s = some (a, rest) → rest.length ≤ s.length) :
    ∀ (f f' : Nat) (s : Bytes), s.length < f → (squashGo false s).length < f' →
      (recipientListGo scan f' (squashGo false s)).map (List.map key) =
        (recipientListGo scan f s).map (List.map key) := by
  intro f
  induction f with
  | zero => intro f' s h; omega
  | succ f ih =>
    intro f' s hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      have tail : ∀ (e e' : List α) (rest : Bytes), e'.map key = e.map key →
          rest.length < f + 1 → (squashGo false rest).length < f' + 1 →
          (recipientTail scan f' e' (squashGo false rest)).map (List.map key) =
            (recipientTail scan f e rest).map (List.map key) := by
        intro e e' rest he hr hr'
        have hdl := dropWhile_length_le isWsp rest
        have hdl' := dropWhile_length_le isWsp (squashGo false rest)
        unfold recipientTail
        rw [squashGo_dropWhile_wsp] at hdl' ⊢
        cases hd : rest.dropWhile isWsp with
        | nil =>
          simp only [squashGo, squashGo_false_isEmpty]
          cases rest.isEmpty <;> simp [he]
        | cons y r =>
          rw [hd] at hdl hdl'
          rw [squashGo_false_cons] at hdl' ⊢
          simp only [List.length_cons] at hdl hdl'
          by_cases hy : (y == bComma) = true
          · have hs : (y == bSP) = false := by rw [eq_of_beq hy]; decide
            rw [hs] at hdl' ⊢
            simp only [hy, ite_true]
            have hr1 := dropWhile_length_le isWsp r
            have hr2 := dropWhile_length_le isWsp (squashGo false r)
            rw [squashGo_dropWhile_wsp] at hr2 ⊢
            exact map_append_congr key he
              (ih f' (r.dropWhile isWsp) (by omega) (by omega))
          · simp [hy]
      cases s with
      | nil =>
        rw [show squashGo false ([] : Bytes) = [] from rfl, recipientListGo_nil,
          recipientListGo_nil]
        exact tail [] [] [] rfl hf hf'
      | cons x t =>
        have hc := squashGo_false_cons x t
        by_cases hx : (x == bComma || isWsp x) = true
        · rw [hc, recipientListGo_empty scan f' x _ hx, recipientListGo_empty scan f x t hx, ← hc]
          exact tail [] [] (x :: t) rfl hf hf'
        · rw [hc, recipientListGo_elem scan f' x _ hx, recipientListGo_elem scan f x t hx, ← hc]
          have h := hsq (x :: t)
          cases h1 : scan (x :: t) with
          | none =>
            rw [h1] at h
            cases h2 : scan (squashGo false (x :: t)) with
            | none => rfl
            | some p => rw [h2] at h; simp at h
          | some p =>
            obtain ⟨a, rest⟩ := p
            rw [h1] at h
            cases h2 : scan (squashGo false (x :: t)) with
            | none => rw [h2] at h; simp at h
            | some p' =>
              obtain ⟨a', rest'⟩ := p'
              rw [h2] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨ha, hrest⟩ := h
              have hl := hlen _ _ _ h1
              have hl' := hlen _ _ _ h2
              subst hrest
              exact tail [a] [a'] rest (by simp [ha]) (by omega) (by omega)

/-- A recipient list reads alike for octets that agree up to runs of SP. -/
theorem recipientList_spEq {α β : Type} (key : α → β) {scan : Bytes → Option (α × Bytes)}
    (hsq : ScanSq key scan)
    (hlen : ∀ s a rest, scan s = some (a, rest) → rest.length ≤ s.length)
    {v v' : Bytes} (h : SpEq v v') :
    (recipientList scan v).map (List.map key) = (recipientList scan v').map (List.map key) := by
  unfold SpEq at h
  unfold recipientList
  rw [← recipientListGo_squash key hsq hlen (v.length + 1) (v.length + 1) v (by omega)
      (by have := squashGo_length_le v false; omega),
    ← recipientListGo_squash key hsq hlen (v'.length + 1) (v.length + 1) v' (by omega)
      (by have := squashGo_length_le v false; rw [← h]; omega), h]

end ClientFacts

end Http1Spec.Ref
