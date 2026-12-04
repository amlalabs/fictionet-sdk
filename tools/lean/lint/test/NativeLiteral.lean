import FictionetLintTest

/-! Full constructions of a native record: this file must fail to build. -/

def origin : FictionetLintTest.Pair := { left := 0, right := 0 }
-- error: fragile proof (literal): a full structure literal of the native record FictionetLintTest.Pair; write `{ x with … }` of a value the code made, or use its frame

def unit : FictionetLintTest.Pair := ⟨1, 1⟩
-- error: fragile proof (literal): a full construction of the native record FictionetLintTest.Pair; write `{ x with … }` of a value the code made, or use its frame
