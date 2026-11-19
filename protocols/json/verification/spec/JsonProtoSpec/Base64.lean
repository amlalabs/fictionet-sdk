module

public import Lean.Elab.Tactic.Omega

/-!
# Unpadded base64url wire requirements

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 4648 §5 | Use the URL-safe alphabet in the specified order. | `symbol`, `digit` |
| 7515 §2 and Appendix C | JWS omits padding, line breaks and whitespace. The last group has zero, two or three symbols. | `encode`, `decode`, `unpack` |
| 4648 §3.3 | Reject bytes outside the alphabet when the referring specification grants no exception. | `decode`, `digit` |
| 4648 §3.5 | Set unused encoded bits to zero. A decoder may refuse nonzero unused bits. | `encode`, `unpack` |
-/

public section

namespace JsonProtoSpec.Base64

/-- RFC 4648 §5 maps sextets to ASCII in this order. -/
def symbol (digit : Nat) : Nat :=
  if digit < 26 then 65 + digit
  else if digit < 52 then 97 + (digit - 26)
  else if digit < 62 then 48 + (digit - 52)
  else if digit = 62 then 45 else 95

/-- Only the URL-safe alphabet is accepted. -/
def digit (byte : Nat) : Option Nat :=
  if 65 ≤ byte ∧ byte ≤ 90 then some (byte - 65)
  else if 97 ≤ byte ∧ byte ≤ 122 then some (byte - 97 + 26)
  else if 48 ≤ byte ∧ byte ≤ 57 then some (byte - 48 + 52)
  else if byte = 45 then some 62
  else if byte = 95 then some 63
  else none

theorem digit_symbol {d : Nat} (hd : d < 64) : digit (symbol d) = some d := by
  unfold symbol
  split <;> try split <;> try split <;> try split
  all_goals unfold digit
  all_goals repeat' first | omega | (congr 1 <;> omega) | split

theorem symbol_of_digit {byte d : Nat} (h : digit byte = some d) :
    d < 64 ∧ symbol d = byte := by
  unfold digit at h
  repeat' first
    | split at h
    | injection h with h
    | contradiction
  all_goals subst d
  all_goals unfold symbol
  all_goals repeat' first | split | omega

/-- Unpadded base64url over octet values, written as natural numbers for the
arithmetic that splits and recombines bits. -/
def encode : List Nat → List Nat
  | [] => []
  | [a] => [symbol (a / 4), symbol (a % 4 * 16)]
  | [a, b] => [symbol (a / 4), symbol (a % 4 * 16 + b / 16), symbol (b % 16 * 4)]
  | a :: b :: c :: tail =>
      symbol (a / 4) :: symbol (a % 4 * 16 + b / 16) ::
      symbol (b % 16 * 4 + c / 64) :: symbol (c % 64) :: encode tail

/-- Decode sextets in groups of four. An incomplete group may contain two or
three sextets, but its unused low bits must be zero (RFC 4648 §3.5). -/
def unpack : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | [p, q] => if q % 16 = 0 then some [p * 4 + q / 16] else none
  | [p, q, r] =>
      if r % 4 = 0 then some [p * 4 + q / 16, q % 16 * 16 + r / 4] else none
  | p :: q :: r :: s :: tail => do
      let rest ← unpack tail
      some ((p * 4 + q / 16) :: (q % 16 * 16 + r / 4) :: (r % 4 * 64 + s) :: rest)

/-- RFC 7515 §2 excludes padding and every character outside the alphabet. -/
def decode (text : List Nat) : Option (List Nat) := do
  let digits ← text.mapM digit
  unpack digits

private theorem digit_encode (raw : List Nat) (h : ∀ n ∈ raw, n < 256) :
    (encode raw).mapM digit = some ((encode raw).filterMap digit) := by
  match raw with
  | [] => rfl
  | [a] =>
    have ha := h a (by simp)
    simp [encode, List.mapM_cons, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 < 64)]
  | [a, b] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp [encode, List.mapM_cons, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 < 64)]
  | a :: b :: c :: tail =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have ht := digit_encode tail (fun n hn => h n (by simp [hn]))
    simp [encode, List.mapM_cons, ht, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 + c / 64 < 64),
      digit_symbol (by omega : c % 64 < 64)]

theorem decode_encode (raw : List Nat) (h : ∀ n ∈ raw, n < 256) :
    decode (encode raw) = some raw := by
  match raw with
  | [] => rfl
  | [a] =>
    have ha := h a (by simp)
    simp [decode, encode, List.mapM_cons, unpack, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 < 64), show a % 4 * 16 % 16 = 0 by omega]
    omega
  | [a, b] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp [decode, encode, List.mapM_cons, unpack, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 < 64), show b % 16 * 4 % 4 = 0 by omega,
      show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega]
    omega
  | a :: b :: c :: tail =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have htail : ∀ n ∈ tail, n < 256 := fun n hn => h n (by simp [hn])
    have roundtrip := decode_encode tail htail
    rw [decode, digit_encode tail htail] at roundtrip
    change unpack ((encode tail).filterMap digit) = some tail at roundtrip
    simp [decode, encode, List.mapM_cons, unpack, digit_encode tail htail, roundtrip,
      digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 + c / 64 < 64),
      digit_symbol (by omega : c % 64 < 64),
      show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega]
    constructor <;> omega

theorem encode_length (raw : List Nat) :
    (encode raw).length = (raw.length * 4 + 2) / 3 := by
  match raw with
  | [] | [_] | [_, _] => simp [encode]
  | a :: b :: c :: tail =>
    have ih := encode_length tail
    simp only [encode, List.length_cons]
    omega

private theorem unpack_sound (digits raw : List Nat) (h : ∀ n ∈ digits, n < 64)
    (decoded : unpack digits = some raw) :
    (∀ n ∈ raw, n < 256) ∧ encode raw = digits.map symbol := by
  match digits with
  | [] =>
    simp [unpack] at decoded
    subst raw
    simp [encode]
  | [_] => simp [unpack] at decoded
  | [p, q] =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    simp only [unpack] at decoded
    split at decoded
    next hz =>
      injection decoded with he
      subst raw
      simp [encode, show p * 4 + q / 16 < 256 by omega,
        show (p * 4 + q / 16) / 4 = p by omega]
      congr 1
      omega
    next => contradiction
  | [p, q, r] =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    have hr := h r (by simp)
    simp only [unpack] at decoded
    split at decoded
    next hz =>
      injection decoded with he
      subst raw
      simp [encode, show p * 4 + q / 16 < 256 by omega,
        show q % 16 * 16 + r / 4 < 256 by omega,
        show (p * 4 + q / 16) / 4 = p by omega]
      constructor <;> congr 1 <;> omega
    next => contradiction
  | p :: q :: r :: s :: tail =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    have hr := h r (by simp)
    have hs := h s (by simp)
    cases ht : unpack tail with
    | none => simp [unpack, ht] at decoded
    | some rest =>
      simp [unpack, ht] at decoded
      subst raw
      obtain ⟨valid, reencoded⟩ := unpack_sound tail rest (fun n hn => h n (by simp [hn])) ht
      constructor
      · intro n hn
        simp only [List.mem_cons] at hn
        rcases hn with he | he | he | he
        · subst n
          omega
        · subst n
          omega
        · subst n
          omega
        · exact valid n he
      · simp [encode, reencoded, show (p * 4 + q / 16) / 4 = p by omega,
          show (r % 4 * 64 + s) % 64 = s by omega]
        constructor <;> congr 1 <;> omega

private theorem digits_sound (text digits : List Nat) (h : text.mapM digit = some digits) :
    (∀ n ∈ digits, n < 64) ∧ digits.map symbol = text := by
  induction text generalizing digits with
  | nil =>
    simp [List.mapM_nil] at h
    subst digits
    simp
  | cons byte tail ih =>
    cases hd : digit byte with
    | none => simp [List.mapM_cons, hd] at h
    | some d =>
      cases ht : tail.mapM digit with
      | none => simp [List.mapM_cons, hd, ht] at h
      | some ds =>
        simp [List.mapM_cons, hd, ht] at h
        subst digits
        obtain ⟨bound, symbol_eq⟩ := symbol_of_digit hd
        obtain ⟨bounds, text_eq⟩ := ih ds ht
        simpa [symbol_eq, text_eq, bound] using bounds

/-- Every accepted spelling is exactly the canonical spelling of its octets. -/
theorem decode_sound {text raw : List Nat} (h : decode text = some raw) :
    (∀ n ∈ raw, n < 256) ∧ encode raw = text := by
  cases hd : text.mapM digit with
  | none => simp [decode, hd] at h
  | some digits =>
    simp [decode, hd] at h
    obtain ⟨bounded, spelled⟩ := digits_sound text digits hd
    obtain ⟨octets, reencoded⟩ := unpack_sound digits raw bounded h
    exact ⟨octets, reencoded.trans spelled⟩

theorem decode_length {text raw : List Nat} (h : decode text = some raw) :
    raw.length = text.length * 3 / 4 := by
  have size := encode_length raw
  rw [(decode_sound h).2] at size
  omega

end JsonProtoSpec.Base64
