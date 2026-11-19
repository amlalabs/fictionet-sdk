module

public import Aeneas

@[expose] public section

namespace HttpsigInterface

open Aeneas Aeneas.Std Result

theorem returns {α : Type} {result : Result α} {post : α → Prop} (h : result ⦃ post ⦄) :
    ∃ value, result = .ok value ∧ post value := by
  cases result <;> simp_all

/-- Supported domain of a Structured Fields interface with declared resource limits. -/
structure Limits where
  listMembers : Nat
  innerMembers : Nat
  parameters : Nat
  dictionaryMembers : Nat
  keyChars : Nat
  stringChars : Nat
  tokenChars : Nat
  decodedBytes : Nat
  earliestDate : Int
  latestDate : Int

/-- The minimum supported domain required by RFC 9651 §§3.1–3.3.7. -/
def MeetsMinimum (c : Limits) : Prop :=
  1024 ≤ c.listMembers ∧ 256 ≤ c.innerMembers ∧ 256 ≤ c.parameters ∧
  1024 ≤ c.dictionaryMembers ∧ 64 ≤ c.keyChars ∧ 1024 ≤ c.stringChars ∧ 512 ≤ c.tokenChars ∧
  16384 ≤ c.decodedBytes ∧ c.earliestDate ≤ -62135596800 ∧ 253402214400 ≤ c.latestDate

end HttpsigInterface
