import Http1Reference.Client

/-!
# Octets up to the length of runs of SP (RFC 9112 5.2)

A user agent replaces each obs-fold with one or more SP, so two decodings of one
response head differ only in the length of runs of SP in the field values.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## Values up to the length of runs of SP -/

/-- Each run of SP cut to one SP. `prevSp`: the octet before was an SP. -/
def squashGo : Bool → Bytes → Bytes
  | _, [] => []
  | prevSp, x :: r =>
    if x == bSP then (if prevSp then squashGo true r else x :: squashGo true r)
    else x :: squashGo false r

/-- The octets agree up to the length of each run of SP. -/
def SpEq (a b : Bytes) : Prop := squashGo false a = squashGo false b

theorem SpEq.refl (a : Bytes) : SpEq a a := rfl

/-- Two field sections with the same names, in order, and values that agree up
to the length of runs of SP. -/
def FoldAgree (fs fs' : List Field) : Prop :=
  Each2 (fun f g => g.name = f.name ∧ SpEq f.value g.value) fs fs'

theorem squashGo_append_other (x : Byte) (hx : (x == bSP) = false) (r : Bytes) :
    ∀ (a : Bytes) (b : Bool), squashGo b (a ++ x :: r) = squashGo b a ++ x :: squashGo false r
  | [], b => by simp [squashGo, hx]
  | y :: a, b => by
    by_cases hy : (y == bSP) = true
    · cases b <;> simp [squashGo, hy, squashGo_append_other x hx r a]
    · simp [squashGo, hy, squashGo_append_other x hx r a]

/-- Joining with a comma keeps the agreement. -/
theorem spEq_comma {a a' w w' : Bytes} (ha : SpEq a a') (hw : SpEq w w') :
    SpEq (a ++ [bComma] ++ w) (a' ++ [bComma] ++ w') := by
  unfold SpEq at *
  have hc : (bComma == bSP) = false := by decide
  simp only [List.append_assoc, List.singleton_append]
  rw [squashGo_append_other bComma hc w a false, squashGo_append_other bComma hc w' a' false,
    ha, hw]

end ClientFacts

end Http1Spec.Ref
