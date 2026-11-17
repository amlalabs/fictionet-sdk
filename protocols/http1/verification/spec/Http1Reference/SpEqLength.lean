import Http1Reference.SpEq
import Http1Reference.SpEqCodingFacts

/-!
# Content-Length reads alike up to runs of SP
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

theorem scanDecGo_squash : ∀ (s : Bytes) (acc : Nat),
    scanDecGo acc (squashGo false s) = ((scanDecGo acc s).1, squashGo false (scanDecGo acc s).2)
  | [], _ => rfl
  | x :: r, acc => by
    rw [squashGo_false_cons]
    by_cases hx : isDigit x = true
    · have hs : (x == bSP) = false := by
        cases hxs : x == bSP with
        | false => rfl
        | true => rw [eq_of_beq hxs] at hx; exact absurd hx (by decide)
      simp only [scanDecGo, hx, ite_true, hs]
      exact scanDecGo_squash r _
    · simp [scanDecGo, hx, squashGo_false_cons]

/-- The digits at the front are read alike, and what follows them is squashed. -/
theorem scanDecElem_squash (s : Bytes) :
    scanDecElem (squashGo false s) = (scanDecElem s).map (fun p => (p.1, squashGo false p.2)) := by
  cases s with
  | nil => rfl
  | cons x r =>
    rw [squashGo_false_cons]
    by_cases hx : isDigit x = true
    · have hs : (x == bSP) = false := by
        cases hxs : x == bSP with
        | false => rfl
        | true => rw [eq_of_beq hxs] at hx; exact absurd hx (by decide)
      simp only [scanDecElem, hx, ite_true, hs, Option.map_some]
      rw [scanDecGo_squash]
    · simp [scanDecElem, hx]

theorem scanDecElem_scanSq : ScanSq (fun n : Nat => n) scanDecElem := by
  intro s
  rw [scanDecElem_squash]
  cases scanDecElem s <;> rfl

theorem scanDecElem_length (s : Bytes) (a : Nat) (rest : Bytes)
    (h : scanDecElem s = some (a, rest)) : rest.length ≤ s.length := by
  obtain ⟨raw, hs, _, _⟩ := Fields.scanDecElem_ok.sound s a rest h
  rw [hs, List.length_append]
  omega

/-- A list of Content-Length values reads the same squashed. -/
theorem recipientList_dec_squash (s : Bytes) :
    recipientList scanDecElem (squashGo false s) = recipientList scanDecElem s := by
  have h := recipientListGo_squash (fun n : Nat => n) scanDecElem_scanSq scanDecElem_length
    (s.length + 1) ((squashGo false s).length + 1) s (by omega) (by omega)
  simpa [recipientList] using h

/-- A Content-Length value reads the same with each run of SP cut to one SP. -/
theorem contentLengthOf_squash (ch : Choices) (v : Bytes) :
    contentLengthOf ch (squashGo false v) = contentLengthOf ch v := by
  unfold contentLengthOf
  simp only [scanDecElem_squash]
  cases h1 : scanDecElem v with
  | none => simp only [Option.map_none, clElems, recipientList_dec_squash]
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases rest with
    | nil => rfl
    | cons x t =>
      simp only [Option.map_some, squashGo_false_cons, clElems]
      rw [← squashGo_false_cons, recipientList_dec_squash]

/-- A Content-Length value reads the same whatever the length of its runs
of SP (SP stands only in the OWS of a list). -/
theorem contentLengthOf_spEq (ch : Choices) {v v' : Bytes} (h : SpEq v v') :
    contentLengthOf ch v = contentLengthOf ch v' := by
  unfold SpEq at h
  rw [← contentLengthOf_squash ch v, ← contentLengthOf_squash ch v', h]

end ClientFacts

end Http1Spec.Ref

