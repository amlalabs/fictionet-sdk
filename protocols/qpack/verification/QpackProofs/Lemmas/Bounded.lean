module

public import QpackProofs.Lemmas.ReadInt

@[expose] public section

set_option autoImplicit false

/-! # Indices a representation can carry

Every index a representation or instruction reads is an integer within the
field index limit (RFC 9204 section 4.1.1). The decoder's address arithmetic
(Base plus a post-Base index, Base minus one minus a relative index) stays in
64 bits because of it. This file imports no translation. -/

namespace QpackRefines

open Qpack

def FieldRef.index : FieldRef → Nat
  | .static i => i
  | .relative i => i
  | .postBase i => i

/-- The index a representation names, if any, is at most `m`. -/
def RepBounded (m : Nat) : Rep → Prop
  | .indexed r => FieldRef.index r ≤ m
  | .literalRef _ r _ => FieldRef.index r ≤ m
  | .literal _ _ _ => True

theorem parseRep_bounded {lim : Qpack.Limits} {bytes rest : Bytes} {rep : Rep}
    (h : parseRep lim bytes = .ok (rep, rest)) : RepBounded (lim.maxValue .fieldIndex) rep := by
  cases bytes with
  | nil => simp [parseRep] at h
  | cons b bs =>
    simp only [parseRep] at h
    split at h
    · split at h
      · cases h
      · rename_i v r hi
        cases h
        have := readInt_le hi
        split <;> simpa [RepBounded, FieldRef.index]
    · split at h
      · split at h
        · cases h
        · rename_i v r hi
          split at h
          · cases h
          · cases h
            have := readInt_le hi
            split <;> simpa [RepBounded, FieldRef.index]
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; trivial
        · split at h
          · split at h
            · cases h
            · rename_i v r hi; cases h
              simpa [RepBounded, FieldRef.index] using readInt_le hi
          · split at h
            · cases h
            · rename_i v r hi
              split at h
              · cases h
              · cases h
                simpa [RepBounded, FieldRef.index] using readInt_le hi

end QpackRefines
