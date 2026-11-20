module

public import AAuth.Identifiers

@[expose] public section

/-! draft-hardt-oauth-aauth-protocol-11 §§11.6.3 and 11.6.3.1: the interaction
requirement and the interaction code a server issues and checks. -/

namespace AAuth.Interaction

open Identifiers

/-- §11.6.3.1: "Crockford base32 ..., the symbol set
    0123456789ABCDEFGHJKMNPQRSTVWXYZ". -/
def alphabet : Text :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
    'J', 'K', 'M', 'N', 'P', 'Q', 'R', 'S', 'T', 'V', 'W', 'X', 'Y', 'Z']

def symbol (c : Char) : Bool := alphabet.contains c

/-- "The hyphen carries no entropy and is not part of the code's value." -/
def codeValue (shown : Text) : Text := shown.filter (· != '-')

/-- A code a server may emit: "Servers MUST NOT emit codes containing
    characters outside this set, other than the optional grouping hyphen",
    and "A code MUST carry at least 40 bits of entropy, at least 8 Crockford
    base32 symbols". -/
def emittable (shown : Text) : Bool :=
  shown.all (fun c => symbol c || c == '-') && 8 ≤ (codeValue shown).length

/-- The entropy of a code whose symbols are "drawn from a cryptographically
    secure random source": five bits a symbol. -/
def entropyBits (shown : Text) : Nat := 5 * (codeValue shown).length

theorem emittable_entropy {shown : Text} (valid : emittable shown = true) :
    40 ≤ entropyBits shown := by
  simp only [emittable, Bool.and_eq_true, decide_eq_true_eq] at valid
  unfold entropyBits
  omega

def upper (c : Char) : Char := if lowerLetter c then Char.ofNat (c.toNat - 32) else c

/-- "on input MUST fold the Crockford decode aliases (I/L → 1, O → 0) before
    comparison", and "Comparison MUST be case-insensitive". -/
def fold (c : Char) : Char :=
  let u := upper c
  if u == 'I' || u == 'L' then '1' else if u == 'O' then '0' else u

/-- "Before comparison, both the server and any party validating the code
    MUST strip all hyphens." -/
def normalize (entered : Text) : Text := (entered.filter (· != '-')).map fold

def sameCode (issued entered : Text) : Bool := normalize issued == normalize entered

/-- §11.6.3: the `url` parameter "MUST use the https scheme and MUST NOT
    contain query or fragment components", and `code` is generated per
    §11.6.3.1. -/
def requirementValid (url code : Text) : Bool := endpointUrl url && emittable code

/-- Where a code stands: usable with a count of failed attempts, consumed,
    or terminally failed after repeated failures. -/
inductive CodeStatus where
  | live (failures : Nat) | consumed | failed
  deriving DecidableEq, Repr

/-- A pending interaction and its code. `expires` is the expiry of the
    pending request: "A code MUST expire no later than the pending
    interaction it is bound to". -/
structure PendingCode where
  code : Text
  expires : Nat
  status : CodeStatus := .live 0
  deriving DecidableEq, Repr

/-- The answer to a code presented at the interaction URL. `linked` ties the
    user's session to the pending interaction and nothing more: "The code is
    a correlation identifier ... It is NOT an authorization credential",
    "the code alone MUST NOT authorize the decision". -/
inductive Presentation where
  | linked | invalidCode | expired
  deriving DecidableEq, Repr

/-- §11.6.3.1 Single use, Rate-limiting and Lifetime. `attempts` is the
    "small number of failed attempts" after which "the server MUST treat the
    pending interaction as terminally failed and return invalid_code". -/
def present (attempts now : Nat) (pending : PendingCode) (entered : Text) :
    PendingCode × Presentation :=
  if pending.expires ≤ now then (pending, .expired)
  else match pending.status with
    | .consumed | .failed => (pending, .invalidCode)
    | .live failures =>
      if sameCode pending.code entered then ({ pending with status := .consumed }, .linked)
      else if attempts ≤ failures + 1 then ({ pending with status := .failed }, .invalidCode)
      else ({ pending with status := .live (failures + 1) }, .invalidCode)

/-- "A code MUST be single-use ... the server MUST reject any later
    presentation of the same code with invalid_code". -/
theorem consumed_never_links (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (consumed : pending.status = .consumed) :
    (present attempts now pending entered).2 ≠ .linked := by
  unfold present
  split
  · simp
  · simp [consumed]

theorem linked_consumes (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (linked : (present attempts now pending entered).2 = .linked) :
    (present attempts now pending entered).1.status = .consumed := by
  unfold present at linked ⊢
  by_cases late : pending.expires ≤ now
  · simp [late] at linked
  · cases status : pending.status with
    | consumed => simp [late, status] at linked
    | failed => simp [late, status] at linked
    | live failures =>
      by_cases same : sameCode pending.code entered = true
      · simp [late, same]
      · by_cases spent : attempts ≤ failures + 1 <;> simp [late, status, same, spent] at linked

theorem single_use (attempts now later : Nat) (pending : PendingCode) (entered again : Text)
    (linked : (present attempts now pending entered).2 = .linked) :
    (present attempts later (present attempts now pending entered).1 again).2 ≠ .linked :=
  consumed_never_links attempts later _ again (linked_consumes attempts now pending entered linked)

/-- "Once the pending request has expired, presenting the code MUST fail with
    expired". -/
theorem expired_code (attempts now : Nat) (pending : PendingCode) (entered : Text)
    (late : pending.expires ≤ now) :
    present attempts now pending entered = (pending, .expired) := by
  simp [present, late]

example : emittable "A1B2-C3D4".toList = true := by decide
example : emittable "A1B2-C3D".toList = false := by decide
example : emittable "A1B2-C3DI".toList = false := by decide
example : sameCode "A1B2-C3D4".toList "a1b2c3d4".toList = true := by decide
example : sameCode "A1B2-C3D0".toList "AIB2-C3DO".toList = true := by decide
example : sameCode "A1B2-C3D4".toList "A1B2-C3D5".toList = false := by decide

end AAuth.Interaction
